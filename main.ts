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

// Count a line's valid placements, capped at cap. Same DP as lineSolve
// but counting instead of boolean. Counts as work.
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

// Line probing: for the most constrained line, enumerate its placements,
// test each with propagation, eliminate contradicting ones, and force the
// cells all surviving placements agree on. Stronger than cell probing on
// loose puzzles because a whole placement sets many cells at once.
// Returns 1 ok, 0 contradiction, -1 budget.
function lineProbe(g, W, H, rows, cols) {
  for (let round = 0; round < 12; round++) {
    if (st.over) return -1;
    // find the line with fewest placements (cap 400)
    let best = null;
    for (let r = 0; r < H; r++) {
      const known = new Int8Array(W);
      let unk = 0;
      for (let c = 0; c < W; c++) { known[c] = g[r * W + c]; if (!known[c]) unk++; }
      if (!unk) continue;
      const n = countPlacements(known, rows[r], 400);
      if (st.over) return -1;
      if (n === 0) return 0;
      if (n === 1) continue;
      if (!best || n < best.n) best = { row: true, idx: r, n, known };
    }
    for (let c = 0; c < W; c++) {
      const known = new Int8Array(H);
      let unk = 0;
      for (let r = 0; r < H; r++) { known[r] = g[r * W + c]; if (!known[r]) unk++; }
      if (!unk) continue;
      const n = countPlacements(known, cols[c], 400);
      if (st.over) return -1;
      if (n === 0) return 0;
      if (n === 1) continue;
      if (!best || n < best.n) best = { row: false, idx: c, n, known };
    }
    if (!best) return 1;
    const placements = enumPlacements(best.known, best.row ? rows[best.idx] : cols[best.idx], 400);
    if (st.over) return -1;
    if (!placements) return 1; // too many to enumerate; stop line probing
    // test each placement
    const survivors = [];
    for (const pl of placements) {
      if (st.over) return -1;
      const g2 = g.slice();
      if (best.row) {
        const r = best.idx;
        for (let c = 0; c < W; c++) g2[r * W + c] = pl[c] ? 1 : 2;
        const pr = propagate(g2, W, H, rows, cols, [r], null);
        if (pr === 1) survivors.push(pl);
        else if (pr === -1) return -1;
      } else {
        const c = best.idx;
        for (let r = 0; r < H; r++) g2[r * W + c] = pl[r] ? 1 : 2;
        const pr = propagate(g2, W, H, rows, cols, null, [c]);
        if (pr === 1) survivors.push(pl);
        else if (pr === -1) return -1;
      }
    }
    if (survivors.length === 0) return 0;
    // force the agreement of all surviving placements
    let changed = false;
    const len = survivors[0].length;
    for (let i = 0; i < len; i++) {
      let allF = true, allE = true;
      for (const pl of survivors) { if (pl[i] !== 1) allF = false; if (pl[i] !== 0) allE = false; }
      if (best.row) {
        const r = best.idx;
        if (allF && g[r * W + i] === 0) { g[r * W + i] = 1; changed = true; }
        else if (allE && g[r * W + i] === 0) { g[r * W + i] = 2; changed = true; }
      } else {
        const c = best.idx;
        if (allF && g[i * W + c] === 0) { g[i * W + c] = 1; changed = true; }
        else if (allE && g[i * W + c] === 0) { g[i * W + c] = 2; changed = true; }
      }
    }
    if (changed) {
      const pr = propagate(g, W, H, rows, cols, null, null);
      if (pr !== 1) return pr;
    } else if (survivors.length === placements.length) {
      return 1; // no placement eliminated and no agreement: stuck
    }
    // else: some placements eliminated but no agreement forced; loop again
    // (the line now has fewer placements, so the next round is stronger)
    if (survivors.length === placements.length && !changed) return 1;
  }
  return 1;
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

// Full probing: for unknown cells (most-constrained lines first), try both
// values with propagation; a contradiction forces the opposite value.
// Probes are capped (PROBE_MAX) so the DFS keeps budget. Returns 1 ok,
// 0 contradiction, -1 budget exhausted.
const PROBE_MAX = 10000;
function probe(g, W, H, rows, cols) {
  let probes = 0;
  for (let round = 0; round < 20; round++) {
    if (st.over || probes >= PROBE_MAX) return st.over ? -1 : 1;
    // order unknown cells by (row unknowns + col unknowns), ascending
    const ru = new Int16Array(H), cu = new Int16Array(W);
    for (let r = 0; r < H; r++) for (let c = 0; c < W; c++) if (g[r * W + c] === 0) { ru[r]++; cu[c]++; }
    const cells = [];
    for (let i = 0; i < W * H; i++) if (g[i] === 0) cells.push(i);
    cells.sort((a, b) => (ru[(a / W) | 0] + cu[a % W]) - (ru[(b / W) | 0] + cu[b % W]));
    let changed = false;
    for (const i of cells.slice(0, 1000)) {
      if (g[i] !== 0) continue;
      if (st.over || probes >= PROBE_MAX) return st.over ? -1 : 1;
      const r = (i / W) | 0, c = i % W;
      probes++;
      const g1 = g.slice(); g1[i] = 1;
      const p1 = propagate(g1, W, H, rows, cols, [r], [c]);
      if (p1 === -1) return -1;
      if (p1 === 0) {
        g[i] = 2; changed = true;
        const pr = propagate(g, W, H, rows, cols, [r], [c]);
        if (pr !== 1) return pr;
        continue;
      }
      probes++;
      const g2 = g.slice(); g2[i] = 2;
      const p2 = propagate(g2, W, H, rows, cols, [r], [c]);
      if (p2 === -1) return -1;
      if (p2 === 0) {
        g[i] = 1; changed = true;
        const pr = propagate(g, W, H, rows, cols, [r], [c]);
        if (pr !== 1) return pr;
      }
    }
    if (!changed) break;
  }
  return 1;
}

// Weighted line marginals: placements weighted by external beliefs w[i]
// (probability cell i is filled, from the perpendicular lines). With
// w[i]=0.5 everywhere this equals the unweighted marginals. Verified
// against brute force and against the unweighted version.
function weightedLineMarginals(known, clue, w) {
  st.work += 2;
  if (st.work > st.limit) { st.over = true; return null; }
  const n = known.length, k = clue.length;
  const wpref = new Float64Array(n + 1);
  wpref[0] = 1;
  for (let i = 0; i < n; i++) wpref[i + 1] = wpref[i] * w[i];
  const blockW = (s, c) => wpref[s + c] / wpref[s];
  const F = Array.from({ length: n + 1 }, () => new Float64Array(k + 1));
  F[0][0] = 1;
  for (let p = 1; p <= n; p++) F[p][0] = (known[p - 1] !== 1) ? F[p - 1][0] * (1 - w[p - 1]) : 0;
  for (let j = 1; j <= k; j++) {
    const c = clue[j - 1];
    for (let p = 0; p <= n; p++) {
      let v = 0;
      if (p > 0 && known[p - 1] !== 1) v += F[p - 1][j] * (1 - w[p - 1]);
      if (p >= c) {
        let ok = true;
        for (let i = p - c; i < p; i++) if (known[i] === 2) { ok = false; break; }
        if (ok) {
          const bw = blockW(p - c, c);
          if (p - c === 0) { if (j === 1) v += bw; }
          else if (known[p - c - 1] !== 1) v += F[p - c - 1][j - 1] * bw * (1 - w[p - c - 1]);
        }
      }
      F[p][j] = v;
    }
  }
  const B = Array.from({ length: n + 1 }, () => new Float64Array(k + 1));
  B[n][k] = 1;
  for (let p = n - 1; p >= 0; p--) B[p][k] = (known[p] !== 1) ? B[p + 1][k] * (1 - w[p]) : 0;
  for (let j = k - 1; j >= 0; j--) {
    const c = clue[j];
    for (let p = n; p >= 0; p--) {
      let v = 0;
      if (p < n && known[p] !== 1) v += B[p + 1][j] * (1 - w[p]);
      if (p + c <= n) {
        let ok = true;
        for (let i = p; i < p + c; i++) if (known[i] === 2) { ok = false; break; }
        if (ok) {
          const bw = blockW(p, c);
          if (p + c === n) { if (j === k - 1) v += bw; }
          else if (known[p + c] !== 1) v += B[p + c + 1][j + 1] * bw * (1 - w[p + c]);
        }
      }
      B[p][j] = v;
    }
  }
  const total = F[n][k];
  if (total === 0) return null;
  const marg = new Float64Array(n);
  for (let j = 0; j < k; j++) {
    const c = clue[j];
    for (let s = 0; s + c <= n; s++) {
      let ok = true;
      for (let i = s; i < s + c; i++) if (known[i] === 2) { ok = false; break; }
      if (!ok) continue;
      const bw = blockW(s, c);
      let pre, suf;
      if (s === 0) pre = (j === 0) ? 1 : 0;
      else pre = (known[s - 1] !== 1) ? F[s - 1][j] * (1 - w[s - 1]) : 0;
      if (pre === 0) continue;
      if (s + c === n) suf = (j === k - 1) ? 1 : 0;
      else suf = (known[s + c] !== 1) ? B[s + c + 1][j + 1] * (1 - w[s + c]) : 0;
      if (suf === 0) continue;
      const ways = pre * bw * suf;
      for (let i = s; i < s + c; i++) marg[i] += ways;
    }
  }
  for (let i = 0; i < n; i++) marg[i] /= total;
  return { marg, total };
}

// Iterative belief refinement (mean-field / belief propagation): row and
// column marginals inform each other over several rounds, so the combined
// belief of a cell accounts for both directions. Returns a Float64Array
// of P(filled) per cell (1/0 for known cells), or null if a line is bad.
function refineBeliefs(g, W, H, rows, cols, iters) {
  const rowB = new Float64Array(W * H).fill(0.5);
  const colB = new Float64Array(W * H).fill(0.5);
  const w = new Float64Array(Math.max(W, H));
  for (let it = 0; it < iters; it++) {
    if (st.over) return null;
    for (let r = 0; r < H; r++) {
      const known = new Int8Array(W);
      for (let c = 0; c < W; c++) { known[c] = g[r * W + c]; w[c] = colB[r * W + c]; }
      const m = weightedLineMarginals(known, rows[r], w);
      if (!m) return null;
      if (st.over) return null;
      for (let c = 0; c < W; c++) if (g[r * W + c] === 0) rowB[r * W + c] = m.marg[c];
    }
    for (let c = 0; c < W; c++) {
      const known = new Int8Array(H);
      for (let r = 0; r < H; r++) { known[r] = g[r * W + c]; w[r] = rowB[r * W + c]; }
      const m = weightedLineMarginals(known, cols[c], w);
      if (!m) return null;
      if (st.over) return null;
      for (let r = 0; r < H; r++) if (g[r * W + c] === 0) colB[r * W + c] = m.marg[r];
    }
  }
  const belief = new Float64Array(W * H);
  for (let i = 0; i < W * H; i++) belief[i] = g[i] === 1 ? 1 : g[i] === 2 ? 0 : (rowB[i] + colB[i]) / 2;
  return belief;
}

// Exact per-cell marginals of a line via counting forward-backward DP.
// Returns { marg: Float64Array (P(filled) per cell), total } or null if the
// line is unsolvable. Verified against brute-force enumeration.
function lineMarginals(known, clue) {
  st.work += 2;
  if (st.work > st.limit) { st.over = true; return null; }
  const n = known.length, k = clue.length;
  const F = Array.from({ length: n + 1 }, () => new Float64Array(k + 1));
  F[0][0] = 1;
  for (let p = 1; p <= n; p++) F[p][0] = (F[p - 1][0] && known[p - 1] !== 1) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const c = clue[j - 1];
    for (let p = 0; p <= n; p++) {
      let v = 0;
      if (p > 0 && known[p - 1] !== 1) v += F[p - 1][j];
      if (p >= c) {
        let ok = true;
        for (let i = p - c; i < p; i++) if (known[i] === 2) { ok = false; break; }
        if (ok) {
          if (p - c === 0) { if (j === 1) v += 1; }
          else if (known[p - c - 1] !== 1) v += F[p - c - 1][j - 1];
        }
      }
      F[p][j] = v;
    }
  }
  const B = Array.from({ length: n + 1 }, () => new Float64Array(k + 1));
  B[n][k] = 1;
  for (let p = n - 1; p >= 0; p--) B[p][k] = (B[p + 1][k] && known[p] !== 1) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const c = clue[j];
    for (let p = n; p >= 0; p--) {
      let v = 0;
      if (p < n && known[p] !== 1) v += B[p + 1][j];
      if (p + c <= n) {
        let ok = true;
        for (let i = p; i < p + c; i++) if (known[i] === 2) { ok = false; break; }
        if (ok) {
          if (p + c === n) { if (j === k - 1) v += 1; }
          else if (known[p + c] !== 1) v += B[p + c + 1][j + 1];
        }
      }
      B[p][j] = v;
    }
  }
  const total = F[n][k];
  if (total === 0) return null;
  const marg = new Float64Array(n);
  for (let j = 0; j < k; j++) {
    const c = clue[j];
    for (let s = 0; s + c <= n; s++) {
      let ok = true;
      for (let i = s; i < s + c; i++) if (known[i] === 2) { ok = false; break; }
      if (!ok) continue;
      let pre, suf;
      if (s === 0) pre = (j === 0) ? 1 : 0;
      else pre = (known[s - 1] !== 1) ? F[s - 1][j] : 0;
      if (pre === 0) continue;
      if (s + c === n) suf = (j === k - 1) ? 1 : 0;
      else suf = (known[s + c] !== 1) ? B[s + c + 1][j + 1] : 0;
      if (suf === 0) continue;
      const ways = pre * suf;
      for (let i = s; i < s + c; i++) marg[i] += ways;
    }
  }
  for (let i = 0; i < n; i++) marg[i] /= total;
  return { marg, total };
}

// Safe agreement decimation: fix the most confident cells (from refined
// beliefs) in small batches; after each batch, propagate. If a batch
// contradicts, REVERT it and stop decimating (earlier progress is kept).
// This makes decimation safe: a wrong batch never kills the puzzle.
// Returns 1 ok, 0 contradiction, -1 budget.
function decimate(g, W, H, rows, cols) {
  for (let round = 0; round < 40; round++) {
    if (st.over) return -1;
    const order = computeOrder(g, W, H, rows, cols);
    if (st.over) return -1;
    if (!order) return 0;
    const batch = [];
    for (const o of order) {
      if (o.conf < 0.45) break;
      if (g[o.cell] === 0) batch.push(o);
      if (batch.length >= 30) break;
    }
    if (batch.length === 0) return 1;
    const saved = g.slice();
    for (const o of batch) g[o.cell] = o.val;
    const pr = propagate(g, W, H, rows, cols, null, null);
    if (pr !== 1) {
      g.set(saved);
      return 1;
    }
  }
  return 1;
}
// unknown cells sorted by confidence (|marginal-0.5|) descending, each with
// its likelier value. Computed ONCE per puzzle (marginals are expensive),
// so the DFS below stays cheap per node. Returns null if a line is bad.
// Branching order from iteratively refined beliefs: unknown cells sorted
// by confidence (|belief-0.5|) descending, each with its likelier value.
// Returns null if a line is bad or the budget is exhausted.
function computeOrder(g, W, H, rows, cols) {
  const belief = refineBeliefs(g, W, H, rows, cols, 6);
  if (st.over) return null;
  if (!belief) return null;
  const cells = [];
  for (let i = 0; i < W * H; i++) {
    if (g[i] !== 0) continue;
    const b = belief[i];
    cells.push({ cell: i, val: b > 0.5 ? 1 : 2, conf: Math.abs(b - 0.5) });
  }
  cells.sort((a, b) => b.conf - a.conf);
  return cells;
}

// Cell DFS on a static marginal order: branch on the first still-unknown
// cell in the order, likelier value first. Cheap per node (propagate only).
// Returns the solved grid or null.
function staticDFS(g, W, H, rows, cols, order) {
  if (st.over) return null;
  let bi = -1, bv = 1;
  for (const o of order) if (g[o.cell] === 0) { bi = o.cell; bv = o.val; break; }
  if (bi === -1) {
    for (let i = 0; i < W * H; i++) if (g[i] === 0) { bi = i; bv = 1; break; }
    if (bi === -1) return g;
  }
  if (++st.work > st.limit) { st.over = true; return null; }
  const r = (bi / W) | 0, c = bi % W;
  for (const v of [bv, 3 - bv]) {
    const g2 = g.slice();
    g2[bi] = v;
    const pr = propagate(g2, W, H, rows, cols, [r], [c]);
    if (pr !== 1) { if (st.over) return null; continue; }
    const s = staticDFS(g2, W, H, rows, cols, order);
    if (s) return s;
    if (st.over) return null;
  }
  return null;
}
function solvePuzzle(W, H, rows, cols) {
  st.work = 0; st.over = false;
  st.limit = 20000 + (W * H) * 8;
  const g = new Int8Array(W * H);
  const dbg = !!process.env.NONO_DEBUG;
  const knownCount = () => { let n = 0; for (let i = 0; i < W * H; i++) if (g[i] !== 0) n++; return n; };
  const p0 = propagate(g, W, H, rows, cols, null, null);
  if (dbg) console.error('propagate ->', p0, 'work', st.work, 'known', knownCount());
  if (p0 !== 1) return g;
  const pr = probe(g, W, H, rows, cols);
  if (dbg) console.error('probe ->', pr, 'work', st.work, 'known', knownCount(), 'over', st.over);
  if (pr !== 1) return g;
  const lp = lineProbe(g, W, H, rows, cols);
  if (dbg) console.error('lineProbe ->', lp, 'work', st.work, 'known', knownCount(), 'over', st.over);
  if (lp !== 1) return g;
  const p1 = propagate(g, W, H, rows, cols, null, null);
  if (dbg) console.error('propagate2 ->', p1, 'work', st.work, 'known', knownCount());
  if (p1 !== 1) return g;
  const dc = decimate(g, W, H, rows, cols);
  if (dbg) console.error('decimate ->', dc, 'work', st.work, 'known', knownCount(), 'over', st.over);
  if (dc !== 1) return g;
  const p2 = propagate(g, W, H, rows, cols, null, null);
  if (p2 !== 1) return g;
  const order = computeOrder(g, W, H, rows, cols);
  if (dbg) console.error('order ->', order ? order.length : 'null', 'work', st.work, 'over', st.over);
  if (!order) return g;
  const s = staticDFS(g, W, H, rows, cols, order);
  if (dbg) console.error('dfs ->', s ? 'SOLVED' : 'null', 'work', st.work, 'known', knownCount(), 'over', st.over);
  return s || g;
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
