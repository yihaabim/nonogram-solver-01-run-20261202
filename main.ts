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
const st = { work: 0, limit: 60000, over: false, bpWork: 0, bpLimit: 1e12, bpOver: false, searchNodes: 0, bestUnk: Infinity, nodesAtBest: 0 };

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
  // Marginal-yield gate: probing is only worth its work while each new
  // round keeps forcing cells. practice-i005's marginal yield RISES
  // (0.0054 -> 0.0061 -> 0.0144 -> cascade, 1848 cells by 52727 units)
  // and solves; test4-i006's marginal yield DIES (0.0137 -> 0.0047 ->
  // 0.0008) and starves the BP search. A cumulative-yield gate is wrong:
  // i005's cumulative yield is still 0.0093 when its marginal is already
  // accelerating. So stop only when the LAST round's marginal yield
  // falls below 0.002 cells/unit (dForced*500 < dSpent) after 15000
  // units spent, and hand the grid to the BP search.
  const startWork = st.work;
  let startKnown = 0;
  for (let i = 0; i < W * H; i++) if (g[i] !== 0) startKnown++;
  let prevSpent = 0, prevForced = 0;
  let probes = 0;
  for (let round = 0; round < 20; round++) {
    if (st.over || probes >= PROBE_MAX) return st.over ? -1 : 1;
    // order unknown cells by (row unknowns + col unknowns), ascending
    const ru = new Int16Array(H), cu = new Int16Array(W);
    for (let r = 0; r < H; r++) for (let c = 0; c < W; c++) if (g[r * W + c] === 0) { ru[r]++; cu[c]++; }
    const cells = [];
    for (let i = 0; i < W * H; i++) if (g[i] === 0) cells.push(i);
    cells.sort((a, b) => (ru[(a / W) | 0] + cu[a % W]) - (ru[(b / W) | 0] + cu[b % W]) || a - b);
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
    // Marginal-yield gate (see header): stop when the last round barely
    // forced anything, keep the budget for the BP search.
    const spent = st.work - startWork;
    let known = 0;
    for (let i = 0; i < W * H; i++) if (g[i] !== 0) known++;
    const forced = known - startKnown;
    if (process.env.NONO_DEBUG) console.error('  probe round', round, 'spent', spent, 'forced', forced, 'marginal', (forced - prevForced) + '/' + (spent - prevSpent));
    if (spent > 15000 && (forced - prevForced) * 500 < (spent - prevSpent)) return 1;
    prevSpent = spent; prevForced = forced;
  }
  return 1;
}

// Weighted line marginals: placements weighted by external beliefs w[i]
// (probability cell i is filled, from the perpendicular lines). With
// w[i]=0.5 everywhere this equals the unweighted marginals. Verified
// against brute force and against the unweighted version.

// Iterative belief refinement (mean-field / belief propagation): row and
// column marginals inform each other over several rounds, so the combined
// belief of a cell accounts for both directions. Returns a Float64Array
// of P(filled) per cell (1/0 for known cells), or null if a line is bad.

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

// ---------- Log-domain sum-product belief propagation (STRATEGY-BIG §2) ----------
// Messages are log-probabilities over {0=empty, 1=filled}, stored per cell
// and per direction: r2c = row-factor -> cell, c2r = col-factor -> cell.
// The cell -> factor message is the opposite direction's factor -> cell
// message (each cell has exactly two factors), so only two arrays are kept.
// Known cells have fixed messages (log 1 for their value, -Infinity else)
// and are never questioned by BP. Damping alpha mixes the new message with
// the old one in log domain, then renormalizes. Sweep order is fixed
// (rows ascending, then cols ascending); no randomness, no clock.

const LOG_HALF = Math.log(0.5);

// log(exp(a)+exp(b)), stable; -Infinity is the log of 0.
function lse2(a, b) {
  if (a === -Infinity) return b;
  if (b === -Infinity) return a;
  const m = a > b ? a : b;
  const d = a > b ? a - b : b - a;
  return d > 40 ? m : m + Math.log1p(Math.exp(-d));
}

// Scratch buffers for bpFactorMessage, sized by the largest line.
// F/B are (maxN+1) x (maxK+1) flat tables, stride maxK+1; ps/pb are
// prefix sums of the incoming log-1 messages (pb counts -Infinity cells,
// so a block sum containing a forbidden cell stays -Infinity, never NaN).
function bpScratch(maxN, maxK) {
  const stride = maxK + 1;
  return {
    K: maxK,
    F: new Float64Array((maxN + 1) * stride),
    B: new Float64Array((maxN + 1) * stride),
    ps: new Float64Array(maxN + 1),
    pb: new Float64Array(maxN + 1),
    known: new Int8Array(maxN),
    inL0: new Float64Array(maxN), inL1: new Float64Array(maxN),
    outL0: new Float64Array(maxN), outL1: new Float64Array(maxN),
  };
}

// Factor -> variable message for ONE line, in log domain.
// known: Int8Array(n) (0 unknown, 1 filled, 2 empty) — carried for the
// interface; known-ness is encoded in inL0/inL1 (-Infinity for the
// impossible value), so the DP never needs to read it. clue: number[].
// inL0/inL1: Float64Array(n) = log incoming cell->factor message per cell.
// outL0/outL1: Float64Array(n) = log outgoing factor->cell message,
// normalized so exp(outL0)+exp(outL1) = 1. scr: bpScratch buffers.
// Returns false when the line has no valid placement (contradiction) or
// the BP work budget is exhausted (check st.bpOver to tell them apart).
// The message EXCLUDES the cell's own incoming message (per-edge rule):
//   m_f->x(0) = logsumexp_j (F[x][j] + B[x+1][j])
//   m_f->x(1) = logsumexp over blocks j starting at s covering x of
//               (prefix + gap + block cells except x + gap + suffix)
// With uniform incoming messages this equals the exact line marginals.
function bpFactorMessage(known, clue, inL0, inL1, outL0, outL1, scr) {
  st.bpWork += (known.length + 1) * (clue.length + 1);
  if (st.bpWork > st.bpLimit) { st.bpOver = true; return false; }
  const n = known.length, k = clue.length, K = scr.K;
  const F = scr.F, B = scr.B, ps = scr.ps, pb = scr.pb;
  const stride = K + 1;
  ps[0] = 0; pb[0] = 0;
  for (let i = 0; i < n; i++) {
    if (inL1[i] === -Infinity) { ps[i + 1] = ps[i]; pb[i + 1] = pb[i] + 1; }
    else { ps[i + 1] = ps[i] + inL1[i]; pb[i + 1] = pb[i]; }
  }
  const blockSum = (s, e) => (pb[e] - pb[s] > 0) ? -Infinity : ps[e] - ps[s];
  // forward: F[p*stride+j] = log weight of first p cells with j blocks placed
  for (let p = 0; p <= n; p++) for (let j = 0; j <= k; j++) F[p * stride + j] = -Infinity;
  F[0] = 0;
  for (let p = 1; p <= n; p++) {
    const prev = F[(p - 1) * stride];
    F[p * stride] = prev === -Infinity ? -Infinity : prev + inL0[p - 1];
  }
  for (let j = 1; j <= k; j++) {
    const c = clue[j - 1];
    for (let p = 0; p <= n; p++) {
      let v = -Infinity;
      if (p > 0) {
        const e = F[(p - 1) * stride + j];
        if (e !== -Infinity) v = e + inL0[p - 1];
      }
      if (p >= c) {
        let base = -Infinity;
        if (p - c === 0) { if (j === 1) base = 0; }
        else {
          const f = F[(p - c - 1) * stride + j - 1];
          if (f !== -Infinity) base = f + inL0[p - c - 1];
        }
        if (base !== -Infinity) {
          const bw = blockSum(p - c, p);
          if (bw !== -Infinity) v = lse2(v, base + bw);
        }
      }
      F[p * stride + j] = v;
    }
  }
  // backward: B[p*stride+j] = log weight of cells p..n-1 with j blocks placed
  for (let p = 0; p <= n; p++) for (let j = 0; j <= k; j++) B[p * stride + j] = -Infinity;
  B[n * stride + k] = 0;
  for (let p = n - 1; p >= 0; p--) {
    const nxt = B[(p + 1) * stride + k];
    B[p * stride + k] = nxt === -Infinity ? -Infinity : nxt + inL0[p];
  }
  for (let j = k - 1; j >= 0; j--) {
    const c = clue[j];
    for (let p = n; p >= 0; p--) {
      let v = -Infinity;
      if (p < n) {
        const e = B[(p + 1) * stride + j];
        if (e !== -Infinity) v = e + inL0[p];
      }
      if (p + c <= n) {
        let base = -Infinity;
        if (p + c === n) { if (j === k - 1) base = 0; }
        else {
          const b = B[(p + c + 1) * stride + j + 1];
          if (b !== -Infinity) base = inL0[p + c] + b;
        }
        if (base !== -Infinity) {
          const bw = blockSum(p, p + c);
          if (bw !== -Infinity) v = lse2(v, base + bw);
        }
      }
      B[p * stride + j] = v;
    }
  }
  if (F[n * stride + k] === -Infinity) return false;
  for (let x = 0; x < n; x++) {
    // value 0: x empty; prefix F[x][j] + suffix B[x+1][j]
    let m0 = -Infinity;
    for (let j = 0; j <= k; j++) {
      const f = F[x * stride + j], b = B[(x + 1) * stride + j];
      if (f !== -Infinity && b !== -Infinity) m0 = lse2(m0, f + b);
    }
    // value 1: x inside block j starting at s
    let m1 = -Infinity;
    for (let j = 0; j < k; j++) {
      const c = clue[j];
      const sLo = Math.max(0, x - c + 1), sHi = Math.min(x, n - c);
      for (let s = sLo; s <= sHi; s++) {
        let pre = -Infinity;
        if (s === 0) { if (j === 0) pre = 0; }
        else {
          const f = F[(s - 1) * stride + j];
          if (f !== -Infinity) pre = f + inL0[s - 1];
        }
        if (pre === -Infinity) continue;
        const b1 = blockSum(s, x), b2 = blockSum(x + 1, s + c);
        if (b1 === -Infinity || b2 === -Infinity) continue;
        let suf = -Infinity;
        if (s + c === n) { if (j === k - 1) suf = 0; }
        else {
          const b = B[(s + c + 1) * stride + j + 1];
          if (b !== -Infinity) suf = inL0[s + c] + b;
        }
        if (suf === -Infinity) continue;
        m1 = lse2(m1, pre + b1 + b2 + suf);
      }
    }
    const z = lse2(m0, m1);
    outL0[x] = m0 - z;
    outL1[x] = m1 - z;
  }
  return true;
}

// Uniform initialization: unknown cells log 0.5, known cells fixed.
// Returns { r2c, c2r } Float64Array(W*H*2).
function bpInitMsg(g, W, H) {
  const r2c = new Float64Array(W * H * 2), c2r = new Float64Array(W * H * 2);
  for (let i = 0; i < W * H; i++) {
    if (g[i] === 1) { r2c[i * 2] = -Infinity; r2c[i * 2 + 1] = 0; c2r[i * 2] = -Infinity; c2r[i * 2 + 1] = 0; }
    else if (g[i] === 2) { r2c[i * 2] = 0; r2c[i * 2 + 1] = -Infinity; c2r[i * 2] = 0; c2r[i * 2 + 1] = -Infinity; }
    else { r2c[i * 2] = LOG_HALF; r2c[i * 2 + 1] = LOG_HALF; c2r[i * 2] = LOG_HALF; c2r[i * 2 + 1] = LOG_HALF; }
  }
  return { r2c, c2r };
}

// Belief P(filled) per cell from the two factor->cell messages.
// Known cells are exactly 1/0. A cell whose two messages contradict
// (row says 1, column says 0) gets belief 0.5 — maximally uncertain —
// instead of NaN; decimation/propagation decides it, never BP alone.
function bpBelief(g, W, H, msg) {
  const belief = new Float64Array(W * H);
  for (let i = 0; i < W * H; i++) {
    if (g[i] === 1) { belief[i] = 1; continue; }
    if (g[i] === 2) { belief[i] = 0; continue; }
    const l0 = msg.r2c[i * 2] + msg.c2r[i * 2];
    const l1 = msg.r2c[i * 2 + 1] + msg.c2r[i * 2 + 1];
    const z = lse2(l0, l1);
    belief[i] = z === -Infinity ? 0.5 : Math.exp(l1 - z);
  }
  return belief;
}

// Sweep loop with damping. msg is updated in place (warm-start: pass the
// previous msg back in). Returns { belief, converged, sweeps, over } or
// null on contradiction. Sweep order is fixed: rows ascending, then cols
// ascending; the col pass reads the just-updated row messages
// (Gauss-Seidel with fixed order, per STRATEGY-BIG §2.2).
function bpRun(g, W, H, rows, cols, msg, maxSweeps, alpha) {
  let maxK = 0;
  for (const cl of rows) if (cl.length > maxK) maxK = cl.length;
  for (const cl of cols) if (cl.length > maxK) maxK = cl.length;
  const scr = bpScratch(Math.max(W, H), maxK);
  let prev = null, belief = bpBelief(g, W, H, msg);
  let converged = false, sweeps = 0;
  for (let sweep = 0; sweep < maxSweeps; sweep++) {
    // row pass: incoming = col->cell message; outgoing -> row->cell.
    // Known cells get their fixed messages here; a fully-known line is
    // skipped (its factor message cannot change anything, and skipping
    // makes BP cheap on nearly-solved grids, e.g. DFS nodes).
    for (let r = 0; r < H; r++) {
      let unk = 0;
      for (let c = 0; c < W; c++) {
        const i = r * W + c;
        scr.known[c] = g[i];
        if (g[i] === 1) { scr.inL0[c] = -Infinity; scr.inL1[c] = 0; msg.r2c[i * 2] = -Infinity; msg.r2c[i * 2 + 1] = 0; }
        else if (g[i] === 2) { scr.inL0[c] = 0; scr.inL1[c] = -Infinity; msg.r2c[i * 2] = 0; msg.r2c[i * 2 + 1] = -Infinity; }
        else { scr.inL0[c] = msg.c2r[i * 2]; scr.inL1[c] = msg.c2r[i * 2 + 1]; unk++; }
      }
      if (unk === 0) continue;
      if (!bpFactorMessage(scr.known.subarray(0, W), rows[r], scr.inL0.subarray(0, W), scr.inL1.subarray(0, W), scr.outL0.subarray(0, W), scr.outL1.subarray(0, W), scr)) {
        if (st.bpOver) return { belief, converged: false, sweeps, over: true };
        return null;
      }
      for (let c = 0; c < W; c++) {
        const i = r * W + c;
        if (g[i] !== 0) continue;
        const n0 = alpha * scr.outL0[c] + (1 - alpha) * msg.r2c[i * 2];
        const n1 = alpha * scr.outL1[c] + (1 - alpha) * msg.r2c[i * 2 + 1];
        const z = lse2(n0, n1);
        msg.r2c[i * 2] = n0 - z;
        msg.r2c[i * 2 + 1] = n1 - z;
      }
    }
    // col pass: incoming = row->cell message; outgoing -> col->cell
    for (let c = 0; c < W; c++) {
      let unk = 0;
      for (let r = 0; r < H; r++) {
        const i = r * W + c;
        scr.known[r] = g[i];
        if (g[i] === 1) { scr.inL0[r] = -Infinity; scr.inL1[r] = 0; msg.c2r[i * 2] = -Infinity; msg.c2r[i * 2 + 1] = 0; }
        else if (g[i] === 2) { scr.inL0[r] = 0; scr.inL1[r] = -Infinity; msg.c2r[i * 2] = 0; msg.c2r[i * 2 + 1] = -Infinity; }
        else { scr.inL0[r] = msg.r2c[i * 2]; scr.inL1[r] = msg.r2c[i * 2 + 1]; unk++; }
      }
      if (unk === 0) continue;
      if (!bpFactorMessage(scr.known.subarray(0, H), cols[c], scr.inL0.subarray(0, H), scr.inL1.subarray(0, H), scr.outL0.subarray(0, H), scr.outL1.subarray(0, H), scr)) {
        if (st.bpOver) return { belief, converged: false, sweeps, over: true };
        return null;
      }
      for (let r = 0; r < H; r++) {
        const i = r * W + c;
        if (g[i] !== 0) continue;
        const n0 = alpha * scr.outL0[r] + (1 - alpha) * msg.c2r[i * 2];
        const n1 = alpha * scr.outL1[r] + (1 - alpha) * msg.c2r[i * 2 + 1];
        const z = lse2(n0, n1);
        msg.c2r[i * 2] = n0 - z;
        msg.c2r[i * 2 + 1] = n1 - z;
      }
    }
    sweeps++;
    prev = belief;
    belief = bpBelief(g, W, H, msg);
    let maxD = 0;
    for (let i = 0; i < W * H; i++) {
      if (g[i] !== 0) continue;
      const d = Math.abs(belief[i] - prev[i]);
      if (d > maxD) maxD = d;
    }
    if (maxD < 1e-3) { converged = true; break; }
  }
  return { belief, converged, sweeps, over: false };
}

// ---------- Unified backtracking search (STRATEGY-BIG §2.3 + §4.1) ----------
// One recursive search instead of two separate phases (decimation, then
// DFS): at each node, propagate; then BP (warm-start). If BP is confident
// about cells, decimate an independent group (or branch the most confident
// cell to its opposite on contradiction). If BP is not confident, probe
// the node (line + cell) and branch on the most balanced cell. This matters
// because a wrong decimation guess can leave a residual that is
// line-consistent yet globally unsatisfiable — only a search that can
// backtrack INTO the decimation decision can recover from that.
// A null return means "this subtree is exhausted"; the caller restores
// grid+messages and tries its own alternative. BP never prunes: a BP
// contradiction falls back to exact marginals for branching.
// Returns the solved grid or null.
const SEARCH_NODES = 500;
const BP_GROUP_MAX = 8;
const BP_GROUP_CONF = 0.45; // belief >= 0.95
const BP_STUCK_CONF = 0.45; // belief < 0.95 -> no decimation, go to probing/branching

function searchRec(g, W, H, rows, cols, msg, first, depth, seedR, seedC, parentBelief) {
  if (st.over || st.bpOver || st.searchNodes >= SEARCH_NODES) return null;
  st.searchNodes++;
  const dbg = !!process.env.NONO_DEBUG;
  // seedR/seedC: which lines changed since the parent propagated (null =
  // full re-propagate; [] = parent already propagated to a fixed point,
  // so this is a no-op that only confirms the fixed point holds).
  const pr = propagate(g, W, H, rows, cols, seedR, seedC);
  if (pr !== 1) return null;
  let unk = 0;
  for (let i = 0; i < W * H; i++) if (g[i] === 0) unk++;
  if (unk === 0) return g;
  // Thrashing abort: if the deepest penetration (bestUnk) has not improved
  // in 150 nodes, this search is churning through wrong BP-guided guesses
  // (test4-i007: 500 nodes, bestUnk stuck at 1836) and will not recover;
  // abort to stop burning wall on a search that will not finish. A
  // productive search descends steadily and improves bestUnk often, so it
  // never triggers.
  if (unk < st.bestUnk) { st.bestUnk = unk; st.nodesAtBest = st.searchNodes; }
  else if (st.searchNodes - st.nodesAtBest > 150) return null;
  // Slow-progress abort: still >25% unknown at node 200. A productive
  // search on these puzzles finishes well before node 200 (i008: 148);
  // a search still this shallow at 200 is thrashing on wrong BP beliefs
  // (test4-i007: bestUnk 1836 at node 200) and will not recover in its
  // remaining budget.
  if (st.searchNodes >= 200 && st.bestUnk > (W * H) / 4) return null;
  // BP beliefs (warm-start), refreshed only at even depths: after a group
  // of <=8 cells is set, the remaining cells' beliefs barely move, so the
  // parent's belief stays a good guide for one more node. This halves the
  // BP cost, which dominates the wall. A null here is a BP artifact, not
  // a proof of unsatisfiability: fall through with belief=null (probing /
  // branching with the exact-marginal fallback decides).
  let belief = parentBelief || null;
  if (!belief || depth % 4 === 0) {
    const res = bpRun(g, W, H, rows, cols, msg, first ? 40 : 10, 0.5);
    if (res && res.over) return null;
    belief = res ? res.belief : null;
  }
  const savedMsgR = msg.r2c.slice(), savedMsgC = msg.c2r.slice();
  const restoreMsg = () => { msg.r2c.set(savedMsgR); msg.c2r.set(savedMsgC); };
  if (belief) {
    const cands = [];
    for (let i = 0; i < W * H; i++) {
      if (g[i] !== 0) continue;
      const conf = Math.abs(belief[i] - 0.5);
      if (conf >= BP_STUCK_CONF) cands.push({ cell: i, conf, val: belief[i] > 0.5 ? 1 : 2 });
    }
    if (cands.length > 0) {
      cands.sort((a, b) => b.conf - a.conf || a.cell - b.cell);
      const usedR = new Uint8Array(H), usedC = new Uint8Array(W);
      const group = [];
      for (const cd of cands) {
        if (group.length >= BP_GROUP_MAX) break;
        if (cd.conf < BP_GROUP_CONF && group.length > 0) break;
        const r = (cd.cell / W) | 0, c = cd.cell % W;
        if (usedR[r] || usedC[c]) continue;
        usedR[r] = 1; usedC[c] = 1;
        group.push(cd);
      }
      if (dbg) console.error('  search depth=' + depth + ' unk=' + unk + ' GROUP n=' + group.length + ' conf=' + group[0].conf.toFixed(3));
      const saved = g.slice();
      const seedR = [], seedC = [];
      for (const cd of group) { seedR.push((cd.cell / W) | 0); seedC.push(cd.cell % W); }
      for (const cd of group) g[cd.cell] = cd.val;
      // Seeded propagate: only the group's rows/cols changed; the cascade
      // follows forced cells. A full re-propagate here cost ~150 legacy
      // units per node and starved the search budget.
      const prG = propagate(g, W, H, rows, cols, seedR, seedC);
      if (prG === 1) {
        const s = searchRec(g, W, H, rows, cols, msg, false, depth + 1, [], [], belief);
        if (s) return s;
        g.set(saved); restoreMsg();
      } else if (prG === -1) { g.set(saved); restoreMsg(); return null; }
      else { g.set(saved); restoreMsg(); }
      // group failed (now or deeper): branch the most confident cell to its opposite
      const x = group[0];
      g[x.cell] = 3 - x.val;
      const prX = propagate(g, W, H, rows, cols, [(x.cell / W) | 0], [x.cell % W]);
      if (prX === 1) {
        const s = searchRec(g, W, H, rows, cols, msg, false, depth + 1, [], [], belief);
        if (s) return s;
        g.set(saved); restoreMsg();
        return null;
      }
      g.set(saved); restoreMsg();
      if (prX === -1) return null;
      return null;
    }
  }
  // No confident cells (or BP failed): node probing, then branch.
  const lp = dfsLineProbe(g, W, H, rows, cols);
  if (dbg) console.error('  search depth=' + depth + ' unk=' + unk + ' lineProbe=' + lp);
  if (lp === 0) { restoreMsg(); return null; }
  if (lp === -1) { restoreMsg(); return null; }
  if (lp === 1) { const s = searchRec(g, W, H, rows, cols, msg, false, depth + 1, null, null, belief); if (s) return s; restoreMsg(); return null; }
  const cp = dfsCellProbe(g, W, H, rows, cols);
  if (dbg) console.error('  search depth=' + depth + ' unk=' + unk + ' cellProbe=' + cp);
  if (cp === 0) { restoreMsg(); return null; }
  if (cp === -1) { restoreMsg(); return null; }
  if (cp === 1) { const s = searchRec(g, W, H, rows, cols, msg, false, depth + 1, null, null, belief); if (s) return s; restoreMsg(); return null; }
  const b2 = belief || marginalBelief(g, W, H, rows, cols);
  if (!b2) { restoreMsg(); return null; }
  let bi = -1, bestBal = Infinity, bv = 1;
  for (let i = 0; i < W * H; i++) {
    if (g[i] !== 0) continue;
    const bal = Math.abs(b2[i] - 0.5);
    if (bal < bestBal || (bal === bestBal && i < bi)) { bestBal = bal; bi = i; bv = b2[i] > 0.5 ? 1 : 2; }
  }
  if (bi === -1) { restoreMsg(); return g; }
  if (dbg) console.error('  search depth=' + depth + ' unk=' + unk + ' BRANCH cell=' + bi + ' belief=' + b2[bi].toFixed(3));
  const r = (bi / W) | 0, c = bi % W;
  for (const v of [bv, 3 - bv]) {
    const g2 = g.slice();
    g2[bi] = v;
    const s = searchRec(g2, W, H, rows, cols, msg, false, depth + 1, [r], [c], belief);
    if (s) return s;
    if (st.over || st.bpOver || st.searchNodes >= SEARCH_NODES) { restoreMsg(); return null; }
  }
  restoreMsg();
  return null;
}

function searchBig(g, W, H, rows, cols, msg) {
  st.bestUnk = Infinity; st.nodesAtBest = 0;
  return searchRec(g, W, H, rows, cols, msg, true, 0, null, null, null);
}

// ---------- Dynamic DFS (STRATEGY-BIG §4.1) ----------
// Closer for the residual after decimation: at EVERY node it re-measures
// (line probing on the most-constrained line, limited cell probing, then
// a fresh warm-start BP belief) instead of following a static order.
// BP here is only a branch-ordering heuristic: a BP contradiction falls
// back to exact per-line marginals and NEVER prunes a subtree — only
// propagate contradictions prune.
// Returns the solved grid or null (contradiction / budget).
const DFS_LINE_CAP = 50;
const DFS_CELL_PROBES = 12;

// One round of line probing on the most-constrained line (fewest
// placements, cap 50): enumerate its placements, test each with
// propagation, force the agreement of the survivors.
// Returns 1 progress (cells forced), 0 contradiction, -1 budget,
// 2 stuck (no line with 2..cap placements, or nothing forced).
function dfsLineProbe(g, W, H, rows, cols) {
  let best = null;
  for (let r = 0; r < H; r++) {
    const known = new Int8Array(W);
    let unk = 0;
    for (let c = 0; c < W; c++) { known[c] = g[r * W + c]; if (!known[c]) unk++; }
    if (!unk) continue;
    const n = countPlacements(known, rows[r], DFS_LINE_CAP);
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
    const n = countPlacements(known, cols[c], DFS_LINE_CAP);
    if (st.over) return -1;
    if (n === 0) return 0;
    if (n === 1) continue;
    if (!best || n < best.n) best = { row: false, idx: c, n, known };
  }
  if (!best) return 2;
  const placements = enumPlacements(best.known, best.row ? rows[best.idx] : cols[best.idx], DFS_LINE_CAP);
  if (st.over) return -1;
  if (!placements) return 2;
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
  return changed ? 1 : 2;
}

// Limited cell probing at a node: try both values for up to 20 unknown
// cells on the most-constrained lines; a value that contradicts forces
// the opposite. All forces from one pass are applied together (each is
// individually forced, so their conjunction is sound).
// Returns 1 progress, 0 contradiction, -1 budget, 2 stuck.
function dfsCellProbe(g, W, H, rows, cols) {
  const ru = new Int16Array(H), cu = new Int16Array(W);
  for (let r = 0; r < H; r++) for (let c = 0; c < W; c++) if (g[r * W + c] === 0) { ru[r]++; cu[c]++; }
  const cells = [];
  for (let i = 0; i < W * H; i++) if (g[i] === 0) cells.push(i);
  cells.sort((a, b) => (ru[(a / W) | 0] + cu[a % W]) - (ru[(b / W) | 0] + cu[b % W]) || a - b);
  const forced = [];
  for (const i of cells.slice(0, DFS_CELL_PROBES)) {
    if (st.over) return -1;
    const r = (i / W) | 0, c = i % W;
    const g1 = g.slice(); g1[i] = 1;
    const p1 = propagate(g1, W, H, rows, cols, [r], [c]);
    if (p1 === -1) return -1;
    if (p1 === 0) { forced.push([i, 2]); continue; }
    const g2 = g.slice(); g2[i] = 2;
    const p2 = propagate(g2, W, H, rows, cols, [r], [c]);
    if (p2 === -1) return -1;
    if (p2 === 0) forced.push([i, 1]);
  }
  if (forced.length === 0) return 2;
  for (const [i, v] of forced) g[i] = v;
  return 1;
}

// Exact per-line marginals (row+col averaged) as the branching belief
// when BP is unavailable or contradictory. BP never prunes: this fallback
// is exact, so it cannot manufacture a contradiction.
function marginalBelief(g, W, H, rows, cols) {
  const rowB = new Float64Array(W * H).fill(0.5);
  const colB = new Float64Array(W * H).fill(0.5);
  for (let r = 0; r < H; r++) {
    const known = new Int8Array(W);
    for (let c = 0; c < W; c++) known[c] = g[r * W + c];
    const m = lineMarginals(known, rows[r]);
    if (st.over) return null;
    if (!m) continue;
    for (let c = 0; c < W; c++) if (g[r * W + c] === 0) rowB[r * W + c] = m.marg[c];
  }
  for (let c = 0; c < W; c++) {
    const known = new Int8Array(H);
    for (let r = 0; r < H; r++) known[r] = g[r * W + c];
    const m = lineMarginals(known, cols[c]);
    if (st.over) return null;
    if (!m) continue;
    for (let r = 0; r < H; r++) if (g[r * W + c] === 0) colB[r * W + c] = m.marg[r];
  }
  const belief = new Float64Array(W * H);
  for (let i = 0; i < W * H; i++) belief[i] = g[i] === 1 ? 1 : g[i] === 2 ? 0 : (rowB[i] + colB[i]) / 2;
  return belief;
}

// Safe agreement decimation: fix the most confident cells (from refined
// beliefs) in small batches; after each batch, propagate. If a batch
// contradicts, REVERT it and stop decimating (earlier progress is kept).
// This makes decimation safe: a wrong batch never kills the puzzle.
// Returns 1 ok, 0 contradiction, -1 budget.
// unknown cells sorted by confidence (|marginal-0.5|) descending, each with
// its likelier value. Computed ONCE per puzzle (marginals are expensive),
// so the DFS below stays cheap per node. Returns null if a line is bad.
// Branching order from iteratively refined beliefs: unknown cells sorted
// by confidence (|belief-0.5|) descending, each with its likelier value.
// Returns null if a line is bad or the budget is exhausted.

// Cell DFS on a static marginal order: branch on the first still-unknown
// cell in the order, likelier value first. Cheap per node (propagate only).
// Returns the solved grid or null.
function solvePuzzle(W, H, rows, cols) {
  st.work = 0; st.over = false;
  st.limit = 65000;
  st.bpWork = 0; st.bpOver = false; st.searchNodes = 0;
  st.bpLimit = 400000000;
  const g = new Int8Array(W * H);
  const dbg = !!process.env.NONO_DEBUG;
  const knownCount = () => { let n = 0; for (let i = 0; i < W * H; i++) if (g[i] !== 0) n++; return n; };
  const p0 = propagate(g, W, H, rows, cols, null, null);
  if (dbg) console.error('propagate ->', p0, 'work', st.work, 'known', knownCount());
  if (p0 !== 1) return g;
  // Probing finds nothing on loose 60+ puzzles and burns the whole legacy
  // budget (i010 starved at 65000 units before decimateBP ran); skip it
  // there. BP+decimation is the path for big puzzles (STRATEGY-BIG §2.3.2).
  const big = Math.max(W, H) >= 60;
  const pr = big ? 1 : probe(g, W, H, rows, cols);
  if (dbg) console.error('probe ->', pr, 'work', st.work, 'known', knownCount(), 'over', st.over);
  if (pr !== 1) return g;
  const lp = lineProbe(g, W, H, rows, cols);
  if (dbg) console.error('lineProbe ->', lp, 'work', st.work, 'known', knownCount(), 'over', st.over);
  if (lp !== 1) return g;
  const p1 = propagate(g, W, H, rows, cols, null, null);
  if (dbg) console.error('propagate2 ->', p1, 'work', st.work, 'known', knownCount());
  if (p1 !== 1) return g;
  const msg = bpInitMsg(g, W, H);
  const sb = searchBig(g, W, H, rows, cols, msg);
  if (dbg) console.error('searchBig ->', sb ? 'SOLVED' : 'null', 'work', st.work, 'bpWork', st.bpWork, 'searchNodes', st.searchNodes, 'known', knownCount(), 'over', st.over, 'bpOver', st.bpOver);
  if (sb) return sb;
  // No fallback after the BP search fails: SA was built (Step 4),
  // measured on test4-i007/i009, and solved neither (best C ~330-620 vs
  // the <=12 the closure needs); the static DFS likewise never solved a
  // puzzle the BP search failed and only burned the remaining budget.
  // Both were deleted (Step 5 golf). Return the partial grid.
  return g;
}


for (const id of readdirSync(I).sort()) {
  let width = 0, height = 0;
  try {
    const lines = readFileSync(join(I, id, 'puzzle.txt'), 'utf8').split('\n');
    [width, height] = lines[0].split(' ').map(Number);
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
  } catch (e) {
    // One bad puzzle must never kill the whole run: answer it with a
    // format-valid all-empty grid (0 points for that puzzle only) and
    // continue with the next puzzle. If the dimensions themselves could
    // not be parsed, there is no valid grid to write — skip it.
    if (Number.isInteger(width) && Number.isInteger(height) && width > 0 && height > 0) {
      try {
        const blank = Array.from({ length: height }, () => '.'.repeat(width)).join('\n') + '\n';
        mkdirSync(join(O, id), { recursive: true });
        writeFileSync(join(O, id, 'solution.txt'), blank);
      } catch {}
    }
  }
}

