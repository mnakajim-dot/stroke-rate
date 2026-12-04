'use strict';
/*
 * ストロークレート計測
 *
 * 仕組み: 映像を小さなグレースケール画像（48x36）に縮小して約15fpsで記録し、
 * 「今のフレームと τ 秒前のフレームがどれだけ似ているか」を τ ごとに計算する。
 * ローイングは周期運動なので、1ストローク分ずらしたときに最も似る。
 * その周期 T から レート = 60 / T [spm] を求める。
 * カメラの向き・構図に依存せず、漕手が画面内で動いていれば計測できる。
 */

// ---- 設定 ----
const W = 48, H = 36, N = W * H;   // 解析用の縮小サイズ
const SAMPLE_HZ = 15;              // 解析フレームレート
const WINDOW_SEC = 6;              // 保持する映像の秒数（最長周期 + 比較区間 が入る長さ）
const COMPARE_SEC = 1.0;           // 比較に使う直近の区間。短いほど反応が速く、値は揺れやすい
const MIN_SPM = 14, MAX_SPM = 60;  // 検出範囲
const ESTIMATE_MS = 500;           // レート更新間隔
const MIN_CONFIDENCE = 0.20;      // これ未満は「リズムなし」とみなす
const HISTORY_SEC = 180;           // グラフに表示する期間

// ---- 要素 ----
const $ = (id) => document.getElementById(id);
const video = $('video'), demoCanvas = $('demo');
const spmEl = $('spm'), statusEl = $('status');
const chart = $('chart'), cctx = chart.getContext('2d');
const startBtn = $('start'), flipBtn = $('flip'), resetBtn = $('reset');

const work = document.createElement('canvas');
work.width = W; work.height = H;
const wctx = work.getContext('2d', { willReadFrequently: true });

// ---- 状態 ----
let source = null;        // 解析対象（video または demo canvas）
let stream = null;
let facing = 'environment';
let running = false;
let frames = [];          // { t, g: Float32Array }
let history = [];         // { t, spm|null }
let lastSample = 0, lastEstimate = 0, lastGood = 0;
let wakeLock = null;

const params = new URLSearchParams(location.search);
const demoParam = params.get('demo');   // 例: ?demo=28  または ?demo=ramp

// ---- フレーム取得 ----
function grab(now) {
  wctx.drawImage(source, 0, 0, W, H);
  const px = wctx.getImageData(0, 0, W, H).data;
  const g = new Float32Array(N);
  let mean = 0;
  for (let i = 0, j = 0; i < N; i++, j += 4) {
    const v = px[j] * 0.299 + px[j + 1] * 0.587 + px[j + 2] * 0.114;
    g[i] = v; mean += v;
  }
  mean /= N;
  // 明るさの変化（露出・雲）の影響を減らすため平均と分散で正規化
  let varSum = 0;
  for (let i = 0; i < N; i++) { g[i] -= mean; varSum += g[i] * g[i]; }
  const sd = Math.sqrt(varSum / N) || 1;
  for (let i = 0; i < N; i++) g[i] /= sd;

  frames.push({ t: now, g });
  const maxFrames = Math.round(SAMPLE_HZ * WINDOW_SEC * 1.2);
  while (frames.length > maxFrames || (frames.length && now - frames[0].t > WINDOW_SEC * 1000)) frames.shift();
}

// ---- 周期推定 ----
function estimate() {
  const n = frames.length;
  if (n < SAMPLE_HZ * 2) return { spm: null, reason: 'warmup' };
  const dur = (frames[n - 1].t - frames[0].t) / 1000;
  const fps = (n - 1) / dur;
  // 直近 COMPARE_SEC 秒のフレームだけを、lag 前のフレームと比べる
  // → 結果は「直近の 1 ストローク」の周期を反映する
  const seg = Math.max(4, Math.round(fps * COMPARE_SEC));
  const minLag = Math.max(2, Math.floor(fps * 60 / MAX_SPM));
  const maxLag = Math.min(n - seg - 2, Math.ceil(fps * 60 / MIN_SPM));
  if (maxLag <= minLag + 2) return { spm: null, reason: 'warmup' };

  // d[lag] = 平均二乗差（小さいほど似ている）
  const d = new Float64Array(maxLag + 2);
  for (let lag = 1; lag <= maxLag + 1; lag++) {
    let s = 0;
    for (let t = n - seg; t < n; t++) {
      const a = frames[t].g, b = frames[t - lag].g;
      let e = 0;
      for (let i = 0; i < N; i++) { const x = a[i] - b[i]; e += x * x; }
      s += e;
    }
    d[lag] = s / seg;
  }

  let dMax = 0, dMin = Infinity;
  for (let l = minLag; l <= maxLag; l++) { dMax = Math.max(dMax, d[l]); dMin = Math.min(dMin, d[l]); }
  if (dMax <= 0) return { spm: null, reason: 'still' };

  // 谷（極小）を探す。最深の谷に近い深さを持つ最初の谷を採用（2倍周期の誤検出を防ぐ）
  const minima = [];
  for (let l = minLag; l <= maxLag; l++) {
    if (d[l] <= d[l - 1] && d[l] <= d[l + 1]) minima.push(l);
  }
  if (!minima.length) return { spm: null, reason: 'norhythm' };
  const depth = (l) => dMax - d[l];
  const best = Math.max(...minima.map(depth));
  const pick = minima.find((l) => depth(l) >= best * 0.85);

  // 谷の深さ = 周期性の強さ（0〜1）。谷の前にある山との比で評価
  let peak = 0;
  for (let l = 1; l <= pick; l++) peak = Math.max(peak, d[l]);
  const confidence = peak > 0 ? (peak - d[pick]) / peak : 0;
  if (confidence < MIN_CONFIDENCE) return { spm: null, reason: 'norhythm', confidence };

  // 放物線補間で 1フレーム未満の精度に
  const y0 = d[pick - 1], y1 = d[pick], y2 = d[pick + 1];
  const den = y0 - 2 * y1 + y2;
  const off = den > 0 ? Math.max(-0.5, Math.min(0.5, (y0 - y2) / (2 * den))) : 0;
  const period = (pick + off) / fps;
  return { spm: 60 / period, confidence, fps };
}

// ---- 表示 ----
function show(res, now) {
  if (res.spm != null) {
    spmEl.textContent = res.spm.toFixed(1);
    spmEl.classList.remove('stale');
    statusEl.textContent = `計測中  信頼度 ${Math.round(res.confidence * 100)}%  (${res.fps.toFixed(0)} fps)`;
    lastGood = now;
  } else {
    if (now - lastGood > 4000) { spmEl.textContent = '--'; }
    spmEl.classList.add('stale');
    statusEl.textContent = {
      warmup: 'データ収集中…',
      still: '動きがありません',
      norhythm: 'リズムを検出できません（漕手を画面に大きく映してください）',
    }[res.reason] || '';
  }
  history.push({ t: now, spm: res.spm });
  while (history.length && now - history[0].t > HISTORY_SEC * 1000) history.shift();
  drawChart(now);
}

function drawChart(now) {
  const w = chart.width, h = chart.height;
  cctx.clearRect(0, 0, w, h);
  cctx.fillStyle = 'rgba(0,0,0,0.35)';
  cctx.fillRect(0, 0, w, h);
  const vals = history.filter((p) => p.spm != null).map((p) => p.spm);
  let lo = 16, hi = 40;
  if (vals.length) {
    lo = Math.min(lo, Math.floor(Math.min(...vals) / 4) * 4);
    hi = Math.max(hi, Math.ceil(Math.max(...vals) / 4) * 4);
  }
  const y = (v) => h - 8 - (v - lo) / (hi - lo) * (h - 16);
  const x = (t) => w - (now - t) / (HISTORY_SEC * 1000) * w;
  cctx.font = '20px sans-serif';
  cctx.fillStyle = '#aaa';
  cctx.strokeStyle = 'rgba(255,255,255,0.15)';
  cctx.lineWidth = 1;
  for (let v = lo; v <= hi; v += 4) {
    cctx.beginPath(); cctx.moveTo(0, y(v)); cctx.lineTo(w, y(v)); cctx.stroke();
    cctx.fillText(String(v), 4, y(v) - 2);
  }
  cctx.strokeStyle = '#4fc3f7';
  cctx.lineWidth = 3;
  cctx.beginPath();
  let pen = false;
  for (const p of history) {
    if (p.spm == null) { pen = false; continue; }
    if (!pen) cctx.moveTo(x(p.t), y(p.spm)); else cctx.lineTo(x(p.t), y(p.spm));
    pen = true;
  }
  cctx.stroke();
}

// ---- メインループ ----
function loop(now) {
  if (!running) return;
  if (demoParam != null) drawDemo(now);
  if (now - lastSample >= 1000 / SAMPLE_HZ - 2) {
    lastSample = now;
    if (source === demoCanvas || video.readyState >= 2) grab(now);
  }
  if (now - lastEstimate >= ESTIMATE_MS) {
    lastEstimate = now;
    show(estimate(), now);
  }
  requestAnimationFrame(loop);
}

function resetData() {
  frames = []; history = []; lastGood = 0;
  spmEl.textContent = '--';
  drawChart(performance.now());
}

// ---- カメラ ----
async function startCamera() {
  if (!navigator.mediaDevices || !navigator.mediaDevices.getUserMedia) {
    statusEl.textContent = 'このブラウザではカメラを使えません（HTTPSで開いてください）';
    return false;
  }
  stopStream();
  try {
    stream = await navigator.mediaDevices.getUserMedia({
      audio: false,
      video: { facingMode: { ideal: facing }, width: { ideal: 1280 }, height: { ideal: 720 } },
    });
  } catch (e) {
    statusEl.textContent = 'カメラを起動できません: ' + (e.name === 'NotAllowedError' ? 'カメラの使用を許可してください' : e.message);
    return false;
  }
  video.srcObject = stream;
  await video.play().catch(() => {});
  source = video;
  return true;
}

function stopStream() {
  if (stream) stream.getTracks().forEach((t) => t.stop());
  stream = null;
}

async function requestWakeLock() {
  try { if ('wakeLock' in navigator) wakeLock = await navigator.wakeLock.request('screen'); } catch (_) {}
}
document.addEventListener('visibilitychange', () => {
  if (document.visibilityState === 'visible' && running) requestWakeLock();
});

startBtn.addEventListener('click', async () => {
  if (running) {
    running = false;
    stopStream();
    if (wakeLock) { wakeLock.release().catch(() => {}); wakeLock = null; }
    startBtn.textContent = demoParam != null ? 'デモ開始' : 'カメラ開始';
    startBtn.classList.remove('stop');
    flipBtn.disabled = resetBtn.disabled = true;
    statusEl.textContent = '停止しました';
    return;
  }
  if (demoParam != null) {
    source = demoCanvas;
  } else if (!(await startCamera())) {
    return;
  }
  resetData();
  running = true;
  requestWakeLock();
  startBtn.textContent = '停止';
  startBtn.classList.add('stop');
  flipBtn.disabled = demoParam != null;
  resetBtn.disabled = false;
  requestAnimationFrame(loop);
});

flipBtn.addEventListener('click', async () => {
  facing = facing === 'environment' ? 'user' : 'environment';
  resetData();
  await startCamera();
});

resetBtn.addEventListener('click', resetData);

// ---- デモ（テスト用の擬似映像） ----
// ?demo=28 で 28spm 固定、?demo=ramp で 20→36spm を行き来する
let demoPhase = 0, demoLast = null;
function demoRate(now) {
  if (demoParam === 'ramp') return 28 + 8 * Math.sin(now / 1000 / 60 * Math.PI);
  return parseFloat(demoParam) || 28;
}
function drawDemo(now) {
  const dt = demoLast == null ? 0 : (now - demoLast) / 1000;
  demoLast = now;
  demoPhase = (demoPhase + dt * demoRate(now) / 60) % 1;
  // ドライブ 35% / リカバリー 65%。p=0 キャッチ, p=1 フィニッシュ
  const ease = (u) => 0.5 - 0.5 * Math.cos(Math.PI * u);
  const p = demoPhase < 0.35 ? ease(demoPhase / 0.35) : 1 - ease((demoPhase - 0.35) / 0.65);
  const c = demoCanvas.getContext('2d');
  const w = demoCanvas.width, h = demoCanvas.height;
  // 背景（水面・ボート）
  c.fillStyle = '#5b8fb9'; c.fillRect(0, 0, w, h);
  c.fillStyle = '#2f5d80'; c.fillRect(0, h * 0.62, w, h * 0.38);
  const shake = Math.sin(now / 370) * 1.5;   // 手ブレ
  c.save(); c.translate(shake, shake * 0.5);
  c.fillStyle = '#ddd'; c.fillRect(40, 150, 240, 14);
  // 漕手（スティックフィギュア）
  const seatX = 110 + 60 * p;
  const lean = (-0.45 + 0.75 * p);           // 前傾→後傾
  const hipX = seatX, hipY = 140;
  const shX = hipX - Math.sin(lean) * 55, shY = hipY - Math.cos(lean) * 55;
  const footX = 220, footY = 146;
  const handX = shX + (p > 0.8 ? -10 : 40 * (1 - p)) + 35 * (1 - p), handY = shY + 18;
  c.strokeStyle = '#222'; c.lineWidth = 7; c.lineCap = 'round';
  c.beginPath(); c.moveTo(footX, footY);
  c.lineTo((hipX + footX) / 2 + 5, hipY - 30 * (1 - p) - 4); c.lineTo(hipX, hipY); c.stroke();
  c.beginPath(); c.moveTo(hipX, hipY); c.lineTo(shX, shY); c.stroke();
  c.beginPath(); c.moveTo(shX, shY); c.lineTo(handX, handY); c.stroke();
  c.fillStyle = '#222'; c.beginPath(); c.arc(shX - Math.sin(lean) * 14, shY - Math.cos(lean) * 14, 10, 0, 7); c.fill();
  // オール
  c.strokeStyle = '#b5651d'; c.lineWidth = 4;
  c.beginPath(); c.moveTo(handX, handY); c.lineTo(handX + 50 - 100 * p, handY + 60); c.stroke();
  c.restore();
  // センサーノイズ
  for (let i = 0; i < 300; i++) {
    c.fillStyle = Math.random() < 0.5 ? 'rgba(0,0,0,0.25)' : 'rgba(255,255,255,0.25)';
    c.fillRect(Math.random() * w, Math.random() * h, 2, 2);
  }
}

// ---- 初期化 ----
if (demoParam != null) {
  video.hidden = true;
  demoCanvas.hidden = false;
  startBtn.textContent = 'デモ開始';
  statusEl.textContent = `デモモード（${demoParam === 'ramp' ? '20〜36' : (parseFloat(demoParam) || 28)} spm の擬似映像）`;
}
drawChart(performance.now());
