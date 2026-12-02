// Nonogram solver — approach A (walking skeleton): exact line DP + cell DFS.
// Reads /input/<id>/puzzle.txt (or MAKEFUN_INPUT_DIR), writes
// /output/<id>/solution.txt (or MAKEFUN_OUTPUT_DIR). Deterministic: all
// budgets count work (nodes), never wall clock, no randomness, no env.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Cell: 0 unknown, 1 filled, 2 empty.
const st = { work: 0, limit: 1000000, over: false };

// Exact line solver. known: Int8Array(n), clue: number[].
// Returns { bad: true } on contradiction, else { bad: false, forced } where
// forced[i] is 0 (no info), 1 (forced filled), 2 (forced empty).
function lineSolve(known, clue) {
  const n = known.length, k = clue.length;
  const can = Array.from({ length: n + 1 }, () => new Uint8Array(k + 1));
  can[0][0] = 1;
  for (let p = 1; p <= n; p++) can[p][0] = (can[p - 1][0] && known[p - 1] !== 1) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const c = clue[j - 1];
    for (let p = 0; p <= n; p++) {
      let v = 0;
      if (p > 0 && can[p - 1][j] && known[p - 1] !== 1) v = 1;
      if (!v && p >= c) {
        let ok = true;
        for (let i = p - c; i < p; i++) if (known[i] === 2) { ok = false; break; }
        if (ok) {
          if (p - c === 0) { if (j === 1) v = 1; }
          else if (known[p - c - 1] !== 1 && can[p - c - 1][j - 1]) v = 1;
        }
      }
      can[p][j] = v;
    }
  }
  const can2 = Array.from({ length: n + 1 }, () => new Uint8Array(k + 1));
  can2[n][k] = 1;
  for (let p = n - 1; p >= 0; p--) can2[p][k] = (can2[p + 1][k] && known[p] !== 1) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const c = clue[j];
    for (let p = n; p >= 0; p--) {
      let v = 0;
      if (p < n && can2[p + 1][j] && known[p] !== 1) v = 1;
      if (!v && p + c <= n) {
        let ok = true;
        for (let i = p; i < p + c; i++) if (known[i] === 2) { ok = false; break; }
        if (ok) {
          if (p + c === n) { if (j === k - 1) v = 1; }
          else if (known[p + c] !== 1 && can2[p + c + 1][j + 1]) v = 1;
        }
      }
      can2[p][j] = v;
    }
  }
  if (!can[n][k]) return { bad: true };
  const forced = new Int8Array(n);
  const filledPoss = new Uint8Array(n);
  for (let j = 0; j < k; j++) {
    const c = clue[j];
    for (let s = 0; s + c <= n; s++) {
      let ok = true;
      for (let i = s; i < s + c; i++) if (known[i] === 2) { ok = false; break; }
      if (!ok) continue;
      if (s > 0) { if (known[s - 1] === 1 || !can[s - 1][j]) continue; }
      else if (j !== 0) continue;
      if (s + c < n) { if (known[s + c] === 1 || !can2[s + c + 1][j + 1]) continue; }
      else if (j !== k - 1) continue;
      for (let i = s; i < s + c; i++) filledPoss[i] = 1;
    }
  }
  for (let i = 0; i < n; i++) {
    if (known[i] !== 0) continue;
    let emptyPoss = false;
    for (let j = 0; j <= k; j++) if (can[i][j] && can2[i + 1][j]) { emptyPoss = true; break; }
    if (filledPoss[i] && !emptyPoss) forced[i] = 1;
    else if (emptyPoss && !filledPoss[i]) forced[i] = 2;
  }
  return { bad: false, forced };
}

// Line-solve the whole grid to a fixed point (work queue). Returns 1 on
// fixed point, 0 on contradiction or budget exhaustion.
function propagate(g, W, H, rows, cols) {
  const rq = [], cq = [];
  const inR = new Uint8Array(H), inC = new Uint8Array(W);
  for (let r = 0; r < H; r++) { rq.push(r); inR[r] = 1; }
  for (let c = 0; c < W; c++) { cq.push(c); inC[c] = 1; }
  let ri = 0, ci = 0;
  while (ri < rq.length || ci < cq.length) {
    while (ri < rq.length) {
      const r = rq[ri++]; inR[r] = 0;
      const known = new Int8Array(W);
      for (let c = 0; c < W; c++) known[c] = g[r * W + c];
      const res = lineSolve(known, rows[r]);
      if (++st.work > st.limit) { st.over = true; return 0; }
      if (res.bad) return 0;
      for (let c = 0; c < W; c++) {
        if (res.forced[c] && g[r * W + c] === 0) {
          g[r * W + c] = res.forced[c];
          if (!inC[c]) { cq.push(c); inC[c] = 1; }
        }
      }
    }
    while (ci < cq.length) {
      const c = cq[ci++]; inC[c] = 0;
      const known = new Int8Array(H);
      for (let r = 0; r < H; r++) known[r] = g[r * W + c];
      const res = lineSolve(known, cols[c]);
      if (++st.work > st.limit) { st.over = true; return 0; }
      if (res.bad) return 0;
      for (let r = 0; r < H; r++) {
        if (res.forced[r] && g[r * W + c] === 0) {
          g[r * W + c] = res.forced[r];
          if (!inR[r]) { rq.push(r); inR[r] = 1; }
        }
      }
    }
  }
  return 1;
}

// Cell DFS (approach A). Returns the solved grid or null.
function dfs(g, W, H, rows, cols) {
  if (st.over) return null;
  let bi = -1;
  for (let i = 0; i < W * H; i++) if (g[i] === 0) { bi = i; break; }
  if (bi === -1) return g;
  if (++st.work > st.limit) { st.over = true; return null; }
  for (const v of [1, 2]) {
    const g2 = g.slice();
    g2[bi] = v;
    if (!propagate(g2, W, H, rows, cols)) continue;
    const s = dfs(g2, W, H, rows, cols);
    if (s) return s;
    if (st.over) return null;
  }
  return null;
}

function solvePuzzle(W, H, rows, cols) {
  st.work = 0; st.over = false;
  const g = new Int8Array(W * H);
  if (!propagate(g, W, H, rows, cols)) return g;
  return dfs(g, W, H, rows, cols) || g;
}

for (const id of readdirSync(I).sort()) {
  const lines = readFileSync(join(I, id, 'puzzle.txt'), 'utf8').split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  const g = solvePuzzle(width, height, rows, cols);
  const out = [];
  for (let r = 0; r < height; r++) {
    let s = '';
    for (let c = 0; c < width; c++) s += g[r * width + c] === 1 ? '#' : '.';
    out.push(s);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), out.join('\n') + '\n');
}
