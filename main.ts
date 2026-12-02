// Nonogram solver — approach B: exact line DP + full probing + row DFS.
// Reads /input/<id>/puzzle.txt (or MAKEFUN_INPUT_DIR), writes
// /output/<id>/solution.txt (or MAKEFUN_OUTPUT_DIR). Deterministic: all
// budgets count work (line-solve calls), never wall clock, no randomness,
// no env. A puzzle that exhausts its budget yields a valid-format partial
// grid (0 points for that puzzle only) so the run never times out.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Cell: 0 unknown, 1 filled, 2 empty.
const st = { work: 0, limit: 60000, over: false };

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

// Count a line's valid placements, capped at cap (cap+1 means "many").
// Same DP as lineSolve but counting instead of boolean. Counts as work.
function countPlacements(known, clue, cap) {
  if (++st.work > st.limit) st.over = true;
  const n = known.length, k = clue.length;
  const cnt = Array.from({ length: n + 1 }, () => new Float64Array(k + 1));
  cnt[0][0] = 1;
  for (let p = 1; p <= n; p++) cnt[p][0] = (cnt[p - 1][0] && known[p - 1] !== 1) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const c = clue[j - 1];
    for (let p = 0; p <= n; p++) {
      let v = 0;
      if (p > 0 && known[p - 1] !== 1) v += cnt[p - 1][j];
      if (p >= c) {
        let ok = true;
        for (let i = p - c; i < p; i++) if (known[i] === 2) { ok = false; break; }
        if (ok) {
          if (p - c === 0) { if (j === 1) v += 1; }
          else if (known[p - c - 1] !== 1) v += cnt[p - c - 1][j - 1];
        }
      }
      cnt[p][j] = v > cap ? cap : v;
    }
  }
  return cnt[n][k];
}

// Enumerate a line's valid placements (each an Int8Array of 0/1), at most cap.
// Returns null if there are more than cap placements. Counts as work.
function enumPlacements(known, clue, cap) {
  if (++st.work > st.limit) st.over = true;
  const n = known.length, k = clue.length;
  const out = [];
  const cur = new Int8Array(n);
  // suffix minimum space: blocks j..k-1 need sum(clue[j..]) + (k-1-j) gaps
  const suf = new Int16Array(k + 1);
  for (let j = k - 1; j >= 0; j--) suf[j] = suf[j + 1] + clue[j] + (j + 1 < k ? 1 : 0);
  function rec(j, pos) {
    if (out.length >= cap) return;
    if (j === k) {
      for (let i = pos; i < n; i++) if (known[i] === 1) return;
      out.push(cur.slice());
      return;
    }
    const c = clue[j];
    for (let s = pos; s + c <= n; s++) {
      if (s + suf[j] > n) break;
      let gapBad = false;
      for (let i = pos; i < s; i++) if (known[i] === 1) { gapBad = true; break; }
      if (gapBad) break;
      let blkBad = false;
      for (let i = s; i < s + c; i++) if (known[i] === 2) { blkBad = true; break; }
      if (blkBad) continue;
      if (s + c < n && known[s + c] === 1) continue;
      for (let i = s; i < s + c; i++) cur[i] = 1;
      rec(j + 1, s + c + 1);
      for (let i = s; i < s + c; i++) cur[i] = 0;
      if (out.length >= cap) return;
    }
  }
  rec(0, 0);
  return out.length >= cap ? null : out;
}

// Line-solve the grid to a fixed point (work queue). initR/initC are the
// initially dirty row/col indices (null = all). Returns 1 fixed point,
// 0 contradiction, -1 budget exhausted.
function propagate(g, W, H, rows, cols, initR, initC) {
  const rq = [], cq = [];
  const inR = new Uint8Array(H), inC = new Uint8Array(W);
  const seedR = initR || Array.from({ length: H }, (_, i) => i);
  const seedC = initC || Array.from({ length: W }, (_, i) => i);
  for (const r of seedR) if (!inR[r]) { rq.push(r); inR[r] = 1; }
  for (const c of seedC) if (!inC[c]) { cq.push(c); inC[c] = 1; }
  let ri = 0, ci = 0;
  while (ri < rq.length || ci < cq.length) {
    while (ri < rq.length) {
      const r = rq[ri++]; inR[r] = 0;
      const known = new Int8Array(W);
      for (let c = 0; c < W; c++) known[c] = g[r * W + c];
      const res = lineSolve(known, rows[r]);
      if (++st.work > st.limit) { st.over = true; return -1; }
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
      if (++st.work > st.limit) { st.over = true; return -1; }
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

// Full probing: for each unknown cell (most-constrained lines first), try
// both values with propagation; a contradiction forces the opposite value.
// Returns 1 changed-and-stable, 0 contradiction, -1 budget.
function probe(g, W, H, rows, cols) {
  for (let round = 0; round < 60; round++) {
    // order unknown cells by (row unknowns + col unknowns), ascending
    const ru = new Int16Array(H), cu = new Int16Array(W);
    for (let r = 0; r < H; r++) for (let c = 0; c < W; c++) if (g[r * W + c] === 0) { ru[r]++; cu[c]++; }
    const cells = [];
    for (let i = 0; i < W * H; i++) if (g[i] === 0) cells.push(i);
    cells.sort((a, b) => (ru[(a / W) | 0] + cu[a % W]) - (ru[(b / W) | 0] + cu[b % W]));
    let changed = false;
    for (const i of cells) {
      if (g[i] !== 0) continue;
      if (st.over) return -1;
      const r = (i / W) | 0, c = i % W;
      const g1 = g.slice(); g1[i] = 1;
      const p1 = propagate(g1, W, H, rows, cols, [r], [c]);
      if (p1 === -1) return -1;
      if (p1 === 0) {
        g[i] = 2; changed = true;
        const pr = propagate(g, W, H, rows, cols, [r], [c]);
        if (pr !== 1) return pr;
        break;
      }
      const g2 = g.slice(); g2[i] = 2;
      const p2 = propagate(g2, W, H, rows, cols, [r], [c]);
      if (p2 === -1) return -1;
      if (p2 === 0) {
        g[i] = 1; changed = true;
        const pr = propagate(g, W, H, rows, cols, [r], [c]);
        if (pr !== 1) return pr;
        break;
      }
    }
    if (!changed) break;
  }
  return 1;
}

// Row/column DFS: branch on the line (row or col) with fewest valid
// placements. Returns the solved grid or null.
function dfs(g, W, H, rows, cols) {
  if (st.over) return null;
  let solved = true;
  for (let i = 0; i < W * H; i++) if (g[i] === 0) { solved = false; break; }
  if (solved) return g;
  if (++st.work > st.limit) { st.over = true; return null; }
  // pick the line with fewest placements (>1). First rank lines cheaply by
  // unknown-cell count, then count placements only for the top few.
  const cands = [];
  for (let r = 0; r < H; r++) {
    let unk = 0;
    for (let c = 0; c < W; c++) if (g[r * W + c] === 0) unk++;
    if (unk) cands.push({ row: true, idx: r, unk });
  }
  for (let c = 0; c < W; c++) {
    let unk = 0;
    for (let r = 0; r < H; r++) if (g[r * W + c] === 0) unk++;
    if (unk) cands.push({ row: false, idx: c, unk });
  }
  cands.sort((a, b) => a.unk - b.unk);
  let best = null;
  for (const cd of cands.slice(0, 5)) {
    let known, n;
    if (cd.row) {
      known = new Int8Array(W);
      for (let c = 0; c < W; c++) known[c] = g[cd.idx * W + c];
      n = countPlacements(known, rows[cd.idx], 65);
    } else {
      known = new Int8Array(H);
      for (let r = 0; r < H; r++) known[r] = g[r * W + cd.idx];
      n = countPlacements(known, cols[cd.idx], 65);
    }
    if (st.over) return null;
    if (n === 0) return null;
    if (n === 1) continue;
    if (!best || n < best.n) best = { row: cd.row, idx: cd.idx, n, known };
  }
  if (!best) return null;
  const placements = enumPlacements(best.known, best.row ? rows[best.idx] : cols[best.idx], 65);
  if (!placements) return null;
  for (const pl of placements) {
    const g2 = g.slice();
    if (best.row) {
      const r = best.idx;
      for (let c = 0; c < W; c++) g2[r * W + c] = pl[c] ? 1 : 2;
      const pr = propagate(g2, W, H, rows, cols, [r], null);
      if (pr !== 1) { if (st.over) return null; continue; }
    } else {
      const c = best.idx;
      for (let r = 0; r < H; r++) g2[r * W + c] = pl[r] ? 1 : 2;
      const pr = propagate(g2, W, H, rows, cols, null, [c]);
      if (pr !== 1) { if (st.over) return null; continue; }
    }
    const s = dfs(g2, W, H, rows, cols);
    if (s) return s;
    if (st.over) return null;
  }
  return null;
}

function solvePuzzle(W, H, rows, cols) {
  st.work = 0; st.over = false;
  st.limit = 20000 + (W * H) * 10;
  const g = new Int8Array(W * H);
  if (propagate(g, W, H, rows, cols, null, null) !== 1) return g;
  const pr = probe(g, W, H, rows, cols);
  if (pr !== 1) return g;
  if (propagate(g, W, H, rows, cols, null, null) !== 1) return g;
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
