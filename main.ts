// Rubik's Cube solver: Kociemba two-phase search with an improvement loop.
//
// Each scrambled cube is solved by a two-phase search. Phase 1 brings the
// cube into the subgroup G1 = <U, D, R2, F2, L2, B2> (corners and edges
// oriented, the four slice edges in the middle slice); phase 2 solves it
// inside G1. After a first solution the solver keeps probing for strictly
// shorter ones, one bounded probe per length, until a probe finds nothing
// shorter. Every cube is tried in six views -- the three choices of U/D
// axis times the cube and its inverse -- and the shortest solution found
// in any view, mapped back to the original cube, is the answer.
//
// All budgets are node counts, never the wall clock, so two executions
// write the same bytes. All move and pruning tables are generated in
// memory at startup; nothing large is committed.
//
// Coordinates: twist (3^7) and flip (2^11) track orientation, slice
// (C(12,4)) tracks which positions hold the slice edges, corner
// permutation (8!) and UD-edge permutation (8!) track permutation inside
// G1, and slice position (4!) tracks the order of the slice edges.
// Pruning tables are breadth-first distances of projected coordinates:
// (twist, slice), (flip, slice) and (twist, flip) for phase 1, and
// (corner perm, slice position) and (edge perm, slice position) for
// phase 2. The (twist, flip) table is the extra bound that makes the
// phase-1 search tight enough to spend its nodes on shorter solutions.
//
// The cube model is the contest's: facelet order U, R, F, D, L, B; corners
// URF UFL ULB UBR DFR DLF DBL DRB; edges UR UF UL UB DR DF DL DB FR FL BL
// BR. A move is face * 3 + power, power 0 a clockwise quarter turn, 1 a
// half turn, 2 a counter-clockwise quarter turn (half-turn metric).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- cubie model

// The six clockwise quarter turns as cubie permutations / orientation deltas.
const QUARTER = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];
const ID_CP = [0, 1, 2, 3, 4, 5, 6, 7];
const ID_EP = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
const ZERO8 = [0, 0, 0, 0, 0, 0, 0, 0];
const ZERO12 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];

// a after b: first apply b, then a. (The contest checker's multiply.)
function multiply(a, b) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { const j = b.cp[i]; cp[i] = a.cp[j]; co[i] = (a.co[j] + b.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { const j = b.ep[i]; ep[i] = a.ep[j]; eo[i] = (a.eo[j] + b.eo[i]) % 2; }
  return { cp, co, ep, eo };
}
const IDENTITY = { cp: ID_CP, co: ZERO8, ep: ID_EP, eo: ZERO12 };
// All 18 moves as cubie cubes.
const MOVES = [];
for (let f = 0; f < 6; f++) {
  const q = QUARTER[f];
  const h = multiply(q, q);
  MOVES.push(q, h, multiply(h, q));
}
function applyMoves(cube, moves) {
  let c = cube;
  for (const m of moves) c = multiply(c, MOVES[m]);
  return c;
}
function inverseCube(c) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { const j = c.cp[i]; cp[j] = i; co[j] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { const j = c.ep[i]; ep[j] = i; eo[j] = c.eo[i]; }
  return { cp, co, ep, eo };
}
function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

// ------------------------------------------------------- facelets <-> cubies

const FACES = 'URFDLB';
const fle = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [fle('U', 9), fle('R', 1), fle('F', 3)], [fle('U', 7), fle('F', 1), fle('L', 3)],
  [fle('U', 1), fle('L', 1), fle('B', 3)], [fle('U', 3), fle('B', 1), fle('R', 3)],
  [fle('D', 3), fle('F', 9), fle('R', 7)], [fle('D', 1), fle('L', 9), fle('F', 7)],
  [fle('D', 7), fle('B', 9), fle('L', 7)], [fle('D', 9), fle('R', 9), fle('B', 7)],
];
const EDGE_FACELET = [
  [fle('U', 6), fle('R', 2)], [fle('U', 8), fle('F', 2)], [fle('U', 4), fle('L', 2)], [fle('U', 2), fle('B', 2)],
  [fle('D', 6), fle('R', 8)], [fle('D', 2), fle('F', 8)], [fle('D', 4), fle('L', 8)], [fle('D', 8), fle('B', 8)],
  [fle('F', 6), fle('R', 4)], [fle('F', 4), fle('L', 6)], [fle('B', 6), fle('L', 4)], [fle('B', 4), fle('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const want = s[CORNER_FACELET[i][ori]] + s[CORNER_FACELET[i][(ori + 1) % 3]] + s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.indexOf(want);
    if (j < 0) return null;
    cp[i] = j; co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.indexOf(a + b), o = 0;
    if (j < 0) { j = EDGE_COLOR.indexOf(b + a); o = 1; }
    if (j < 0) return null;
    ep[i] = j; eo[i] = o;
  }
  return { cp, co, ep, eo };
}

// ------------------------------------------------------------- coordinates

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const CNK = [];
for (let n = 0; n <= 12; n++) {
  CNK.push([]);
  for (let k = 0; k <= 12; k++) CNK[n].push(k === 0 ? 1 : n < k ? 0 : CNK[n - 1][k - 1] + CNK[n - 1][k]);
}

function getTwist(co) { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + co[i]; return t; }
function setTwist(t) {
  const co = new Array(8); let sum = 0;
  for (let i = 6; i >= 0; i--) { co[i] = t % 3; sum += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (sum % 3)) % 3;
  return co;
}
function getFlip(eo) { let f = 0; for (let i = 0; i < 11; i++) f = f * 2 + eo[i]; return f; }
function setFlip(f) {
  const eo = new Array(12); let sum = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = f % 2; sum += eo[i]; f = (f / 2) | 0; }
  eo[11] = sum % 2;
  return eo;
}
// Slice coordinate: 0 exactly when the four slice edges sit in positions 8-11.
function getSlice(ep) {
  let a = 0, x = 0;
  for (let j = 11; j >= 0; j--) if (ep[j] >= 8) { a += CNK[11 - j][x + 1]; x++; }
  return a;
}
// SLICE_POSITIONS[s] = the four positions (ascending) of the slice edges.
const SLICE_POSITIONS = (() => {
  const out = new Array(495);
  for (let a = 0; a < 9; a++) for (let b = a + 1; b < 10; b++) for (let c = b + 1; c < 11; c++) for (let d = c + 1; d < 12; d++) {
    const ep = ID_EP.slice();
    const pos = [a, b, c, d], rest = [];
    for (let i = 0; i < 12; i++) if (!pos.includes(i)) rest.push(i);
    pos.forEach((p, k) => { ep[p] = 8 + k; });
    rest.forEach((p, k) => { ep[p] = k; });
    out[getSlice(ep)] = pos;
  }
  return out;
})();
function sliceRepresentative(s) {
  const ep = new Array(12), pos = SLICE_POSITIONS[s], rest = [];
  for (let i = 0; i < 12; i++) if (!pos.includes(i)) rest.push(i);
  pos.forEach((p, k) => { ep[p] = 8 + k; });
  rest.forEach((p, k) => { ep[p] = k; });
  return ep;
}
// Permutation of the first 8 positions (Lehmer code), values a permutation of 0..7.
function getPerm8(p) {
  let code = 0;
  for (let i = 0; i < 7; i++) { let cnt = 0; for (let j = i + 1; j < 8; j++) if (p[j] < p[i]) cnt++; code += cnt * FACT[7 - i]; }
  return code;
}
function setPerm8(code) {
  const p = new Array(8), avail = [0, 1, 2, 3, 4, 5, 6, 7];
  for (let i = 0; i < 8; i++) { const f = FACT[7 - i], idx = (code / f) | 0; code -= idx * f; p[i] = avail.splice(idx, 1)[0]; }
  return p;
}
// Slice position coordinate: Lehmer code of the slice edges in positions 8-11.
function getSlicePos(ep) {
  let code = 0;
  for (let i = 0; i < 3; i++) { let cnt = 0; for (let j = i + 1; j < 4; j++) if (ep[8 + j] < ep[8 + i]) cnt++; code += cnt * FACT[3 - i]; }
  return code;
}
function setSlicePos(code) {
  const v = new Array(4), avail = [0, 1, 2, 3];
  for (let i = 0; i < 4; i++) { const f = FACT[3 - i], idx = (code / f) | 0; code -= idx * f; v[i] = avail.splice(idx, 1)[0] + 8; }
  return v;
}

// ------------------------------------------------------------ move tables

const N_TWIST = 2187, N_FLIP = 2048, N_SLICE = 495, N_PERM = 40320, N_SLICEPOS = 24;
// The ten moves of phase 2 (the subgroup G1).
const P2_MOVES = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];

const twistMove = new Uint16Array(N_TWIST * 18);
const flipMove = new Uint16Array(N_FLIP * 18);
const sliceMove = new Uint16Array(N_SLICE * 18);
const cpermMove = new Uint16Array(N_PERM * 18);
const epermMove = new Uint16Array(N_PERM * 18);
const slicePosMove = new Uint16Array(N_SLICEPOS * 18);

function buildMoveTables() {
  for (let t = 0; t < N_TWIST; t++) {
    const c = { cp: ID_CP, co: setTwist(t), ep: ID_EP, eo: ZERO12 };
    for (let m = 0; m < 18; m++) twistMove[t * 18 + m] = getTwist(multiply(c, MOVES[m]).co);
  }
  for (let f = 0; f < N_FLIP; f++) {
    const c = { cp: ID_CP, co: ZERO8, ep: ID_EP, eo: setFlip(f) };
    for (let m = 0; m < 18; m++) flipMove[f * 18 + m] = getFlip(multiply(c, MOVES[m]).eo);
  }
  for (let s = 0; s < N_SLICE; s++) {
    const c = { cp: ID_CP, co: ZERO8, ep: sliceRepresentative(s), eo: ZERO12 };
    for (let m = 0; m < 18; m++) sliceMove[s * 18 + m] = getSlice(multiply(c, MOVES[m]).ep);
  }
  for (let p = 0; p < N_PERM; p++) {
    const cp = setPerm8(p);
    const cc = { cp, co: ZERO8, ep: ID_EP, eo: ZERO12 };
    for (let m = 0; m < 18; m++) cpermMove[p * 18 + m] = getPerm8(multiply(cc, MOVES[m]).cp);
    const ec = { cp: ID_CP, co: ZERO8, ep: cp.concat([8, 9, 10, 11]), eo: ZERO12 };
    for (const m of P2_MOVES) epermMove[p * 18 + m] = getPerm8(multiply(ec, MOVES[m]).ep.slice(0, 8));
  }
  for (let s = 0; s < N_SLICEPOS; s++) {
    const c = { cp: ID_CP, co: ZERO8, ep: ID_EP.slice(0, 8).concat(setSlicePos(s)), eo: ZERO12 };
    for (const m of P2_MOVES) slicePosMove[s * 18 + m] = getSlicePos(multiply(c, MOVES[m]).ep);
  }
}

// --------------------------------------------------------- pruning tables
// Breadth-first distances from the solved projection; 0xFF marks pairs
// that no real cube projects to (never read for a real cube). The queue is
// a typed array with head/tail pointers, so the big (twist, flip) table
// builds in a couple of seconds instead of tens.

function buildPruning(size, start, step) {
  const table = new Uint8Array(size).fill(0xFF);
  const queue = new Int32Array(size);
  let head = 0, tail = 0;
  table[start] = 0;
  queue[tail++] = start;
  while (head < tail) {
    const idx = queue[head++];
    const d = table[idx] + 1;
    step(idx, (nidx) => {
      if (table[nidx] === 0xFF) { table[nidx] = d; queue[tail++] = nidx; }
    });
  }
  return table;
}

let twistSlicePrune, flipSlicePrune, twistFlipPrune, cpermSlicePrune, epermSlicePrune;
function buildPruningTables() {
  twistSlicePrune = buildPruning(N_TWIST * N_SLICE, 0, (idx, emit) => {
    const tw = (idx / N_SLICE) | 0, sl = idx % N_SLICE;
    for (let m = 0; m < 18; m++) emit(twistMove[tw * 18 + m] * N_SLICE + sliceMove[sl * 18 + m]);
  });
  flipSlicePrune = buildPruning(N_FLIP * N_SLICE, 0, (idx, emit) => {
    const fl = (idx / N_SLICE) | 0, sl = idx % N_SLICE;
    for (let m = 0; m < 18; m++) emit(flipMove[fl * 18 + m] * N_SLICE + sliceMove[sl * 18 + m]);
  });
  twistFlipPrune = buildPruning(N_TWIST * N_FLIP, 0, (idx, emit) => {
    const tw = (idx / N_FLIP) | 0, fl = idx % N_FLIP;
    for (let m = 0; m < 18; m++) emit(twistMove[tw * 18 + m] * N_FLIP + flipMove[fl * 18 + m]);
  });
  cpermSlicePrune = buildPruning(N_PERM * N_SLICEPOS, 0, (idx, emit) => {
    const cp = (idx / N_SLICEPOS) | 0, sp = idx % N_SLICEPOS;
    for (const m of P2_MOVES) emit(cpermMove[cp * 18 + m] * N_SLICEPOS + slicePosMove[sp * 18 + m]);
  });
  epermSlicePrune = buildPruning(N_PERM * N_SLICEPOS, 0, (idx, emit) => {
    const ep = (idx / N_SLICEPOS) | 0, sp = idx % N_SLICEPOS;
    for (const m of P2_MOVES) emit(epermMove[ep * 18 + m] * N_SLICEPOS + slicePosMove[sp * 18 + m]);
  });
}
function prune1(tw, fl, sl) {
  const a = twistSlicePrune[tw * N_SLICE + sl];
  const b = flipSlicePrune[fl * N_SLICE + sl];
  const c = twistFlipPrune[tw * N_FLIP + fl];
  return a > b ? (a > c ? a : c) : (b > c ? b : c);
}
function prune2(cp, ep, sp) {
  const a = cpermSlicePrune[cp * N_SLICEPOS + sp];
  const b = epermSlicePrune[ep * N_SLICEPOS + sp];
  const x = a === 0xFF ? 0 : a, y = b === 0xFF ? 0 : b;
  return x > y ? x : y;
}

// ------------------------------------------------------------------- search

// Move-sequence pruning: inside one axis (U/D, R/L, F/B) the two faces
// commute, so a canonical order (rank non-decreasing) loses no solution;
// a repeated face would merge into a single move anyway.
const AXIS = [0, 1, 2, 0, 1, 2];
const RANK = [0, 0, 0, 1, 1, 1];
function skipAfter(mf, lastFace) {
  return lastFace >= 0 && AXIS[mf] === AXIS[lastFace] && RANK[mf] <= RANK[lastFace];
}

const PROBE_ERR = { probe: true };
const budget = { used: 0, limit: 0, probe: 0 };
const path1 = new Array(40).fill(0);
const path2 = new Array(40).fill(0);
let sol2Len = 0;
let variantBest = null;
// Phase-2 start states already known to fail at some depth bound (per
// variant): key -> largest bound that failed. A state that failed at bound
// b fails at every smaller bound, so repeat attempts are skipped.
let p2cache = new Map();

function recordSolution(depth1) {
  const cand = simplify(path1.slice(0, depth1).concat(path2.slice(0, sol2Len)));
  if (variantBest === null || cand.length < variantBest.length) variantBest = cand;
}
function simplify(moves) {
  const out = moves.slice();
  let changed = true;
  while (changed) {
    changed = false;
    for (let i = 0; i + 1 < out.length; i++) {
      const a = out[i], b = out[i + 1];
      if (((a / 3) | 0) === ((b / 3) | 0)) {
        const r = (((a % 3) + 1) + ((b % 3) + 1)) % 4;
        if (r === 0) out.splice(i, 2); else out.splice(i, 2, ((a / 3) | 0) * 3 + (r - 1));
        changed = true;
        break;
      }
    }
  }
  return out;
}

function dfs2(cp, ep, sp, depth, maxDepth, lastFace) {
  if (++budget.used > budget.probe) throw PROBE_ERR;
  if (cp === 0 && ep === 0 && sp === 0) { sol2Len = depth; return true; }
  const rem = maxDepth - depth;
  if (rem === 0 || prune2(cp, ep, sp) > rem) return false;
  for (const m of P2_MOVES) {
    const mf = (m / 3) | 0;
    if (skipAfter(mf, lastFace)) continue;
    path2[depth] = m;
    if (dfs2(cpermMove[cp * 18 + m], epermMove[ep * 18 + m], slicePosMove[sp * 18 + m], depth + 1, maxDepth, mf)) return true;
  }
  return false;
}

function tryPhase2(cubie, depth1, bound2) {
  if (bound2 < 0) return false;
  const c2 = applyMoves(cubie, path1.slice(0, depth1));
  const cp = getPerm8(c2.cp), ep = getPerm8(c2.ep.slice(0, 8)), sp = getSlicePos(c2.ep);
  if (prune2(cp, ep, sp) > bound2) return false;
  const key = (cp * 40320 + ep) * 24 + sp;
  const failedAt = p2cache.get(key);
  if (failedAt !== undefined && failedAt >= bound2) return false;
  if (dfs2(cp, ep, sp, 0, bound2, -1)) { recordSolution(depth1); return true; }
  if (failedAt === undefined || bound2 > failedAt) p2cache.set(key, bound2);
  return false;
}

// Enumerate phase-1 paths of length exactly maxDepth that reach G1 (goals
// at shallower depths are covered by the smaller maxDepth rounds of the
// caller).
function dfs1(tw, fl, sl, depth, maxDepth, lastFace, totalLimit, cubie) {
  if (++budget.used > budget.probe) throw PROBE_ERR;
  if (depth === maxDepth) {
    return tw === 0 && fl === 0 && sl === 0 ? tryPhase2(cubie, depth, totalLimit - depth) : false;
  }
  if (prune1(tw, fl, sl) > maxDepth - depth) return false;
  for (let m = 0; m < 18; m++) {
    const mf = (m / 3) | 0;
    if (skipAfter(mf, lastFace)) continue;
    path1[depth] = m;
    if (dfs1(twistMove[tw * 18 + m], flipMove[fl * 18 + m], sliceMove[sl * 18 + m], depth + 1, maxDepth, mf, totalLimit, cubie)) return true;
  }
  return false;
}

// One complete solution of total length at most L, if the search finds one.
function findSolution(cubie, tw, fl, sl, L) {
  const lb1 = prune1(tw, fl, sl);
  const maxD1 = Math.min(12, L);
  for (let d1 = lb1; d1 <= maxD1; d1++) {
    if (dfs1(tw, fl, sl, 0, d1, -1, L, cubie)) return true;
  }
  return false;
}

// Solve one view of the cube (already rotated and/or inverted): a first
// solution, then an improvement chain of bounded probes, one per length,
// until a probe finds nothing shorter or the cube budget runs out. A
// failed improvement probe gets one deeper retry before the chain ends,
// since a longer probe often finds what the first one missed.
function solveVariant(cubie) {
  const tw = getTwist(cubie.co), fl = getFlip(cubie.eo), sl = getSlice(cubie.ep);
  let floor = prune1(tw, fl, sl);
  if (tw === 0 && fl === 0 && sl === 0) {
    floor = prune2(getPerm8(cubie.cp), getPerm8(cubie.ep.slice(0, 8)), getSlicePos(cubie.ep));
  }
  p2cache = new Map();
  variantBest = null;
  // First solution: bounded probe, escalating total limit.
  budget.probe = Math.min(budget.limit, budget.used + FIRST_PROBE);
  let ok = false;
  try {
    for (let L = 21; L <= 25 && !ok; L++) ok = findSolution(cubie, tw, fl, sl, L);
  } catch (e) { if (e !== PROBE_ERR) throw e; }
  if (!ok) {
    // One retry with everything this cube has left.
    budget.probe = budget.limit;
    try { ok = findSolution(cubie, tw, fl, sl, 24); } catch (e) { if (e !== PROBE_ERR) throw e; }
    if (!ok) return;
  }
  // Improvement chain: probe for a strictly shorter solution; each
  // success earns the next probe. A probe that runs out of nodes gets
  // one deeper retry before the chain ends, since a longer probe
  // searches further in the same order and often finds what the
  // first one missed; only a probe that finishes the search, or a
  // deeper retry that also fails, ends the chain.
  while (variantBest.length > floor) {
    const target = variantBest.length - 1;
    budget.probe = Math.min(budget.limit, budget.used + PROBE_NODES);
    let found = false, exhausted = false;
    try { found = findSolution(cubie, tw, fl, sl, target); }
    catch (e) { if (e !== PROBE_ERR) throw e; exhausted = true; }
    if (!found) {
      // A finished-but-empty probe has already searched the whole
      // space at this length, so a retry would repeat it exactly;
      // only an exhausted probe earns the deeper retry.
      if (!exhausted) break;
      budget.probe = Math.min(budget.limit, budget.used + DEEP_PROBE);
      try { found = findSolution(cubie, tw, fl, sl, target); }
      catch (e) { if (e !== PROBE_ERR) throw e; break; }
    }
    if (!found) break;
  }
}

function invertSequence(moves) {
  const out = new Array(moves.length);
  for (let i = 0; i < moves.length; i++) {
    const m = moves[moves.length - 1 - i];
    out[i] = ((m / 3) | 0) * 3 + ((2 - (m % 3)) % 3);
  }
  return out;
}

// ------------------------------------------- whole-cube rotations (views)
// A view redescribes the cube in a frame turned about the F axis (U->R->D
// ->L) or the R axis (U->F->D->B). The rotation maps are derived from the
// 3D coordinates of the 54 facelets, so no hand-written permutation is
// needed: for each facelet position the table says which old facelet
// rotates into it, which face an old colour is renamed to, and which
// original face a move letter in the rotated frame refers to.

// 3D coordinates of facelet (face 0..5 = U,R,F,D,L,B; n 0..8 row-major).
const FACELET_XYZ = (() => {
  const at = [];
  for (let f = 0; f < 6; f++) {
    for (let n = 0; n < 9; n++) {
      const r = (n / 3) | 0, c = n % 3;
      let x, y, z;
      if (f === 0) { x = c - 1; y = 1; z = r - 1; }        // U
      else if (f === 1) { x = 1; y = 1 - r; z = 1 - c; }   // R
      else if (f === 2) { x = c - 1; y = 1 - r; z = 1; }   // F
      else if (f === 3) { x = c - 1; y = -1; z = 1 - r; }  // D
      else if (f === 4) { x = -1; y = 1 - r; z = c - 1; }  // L
      else { x = 1 - c; y = 1 - r; z = -1; }               // B
      at.push([x, y, z]);
    }
  }
  return at;
})();
const FACE_NORMAL = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
const key3 = (v) => v[0] + ',' + v[1] + ',' + v[2];
// A facelet is its position plus its face's normal: three facelets share
// each corner position, so the position alone does not identify one.
const FACELET_KEY = FACELET_XYZ.map((v, i) => key3(v) + '|' + key3(FACE_NORMAL[(i / 9) | 0]));
const FACELET_INDEX = new Map(FACELET_KEY.map((k, i) => [k, i]));
const NORMAL_FACE = new Map(FACE_NORMAL.map((v, i) => [key3(v), i]));
function applyMat(m, v) {
  return [
    m[0] * v[0] + m[1] * v[1] + m[2] * v[2],
    m[3] * v[0] + m[4] * v[1] + m[5] * v[2],
    m[6] * v[0] + m[7] * v[1] + m[8] * v[2],
  ];
}
// Inverse of a rotation matrix is its transpose.
function transposeMat(m) {
  return [m[0], m[3], m[6], m[1], m[4], m[7], m[2], m[5], m[8]];
}
function makeRotation(mat) {
  const inv = transposeMat(mat);
  const perm = new Array(54), color = new Array(6), back = new Array(6);
  for (let j = 0; j < 54; j++) {
    const oldPos = applyMat(inv, FACELET_XYZ[j]);
    const oldN = applyMat(inv, FACE_NORMAL[(j / 9) | 0]);
    perm[j] = FACELET_INDEX.get(key3(oldPos) + '|' + key3(oldN));
  }
  for (let f = 0; f < 6; f++) color[f] = NORMAL_FACE.get(key3(applyMat(mat, FACE_NORMAL[f])));
  for (let f = 0; f < 6; f++) back[f] = NORMAL_FACE.get(key3(applyMat(inv, FACE_NORMAL[f])));
  return { perm, color, back };
}
const ROTATIONS = [
  { perm: null, color: null, back: null },
  makeRotation([0, 1, 0, -1, 0, 0, 0, 0, 1]),   // about F: U -> R -> D -> L
  makeRotation([1, 0, 0, 0, 0, -1, 0, 1, 0]),   // about R: U -> F -> D -> B
];
function rotateString(s, rot) {
  if (rot.perm === null) return s;
  let out = '';
  for (let j = 0; j < 54; j++) out += FACES[rot.color[FACES.indexOf(s[rot.perm[j]])]];
  return out;
}
function mapBackMoves(moves, back) {
  if (back === null) return moves;
  return moves.map((m) => back[(m / 3) | 0] * 3 + (m % 3));
}

// Node budgets per cube. The set shares one pool: each cube may spend up
// to its fair share of what is left (capped at 35M nodes), and whatever
// it does not spend stays in the pool for the cubes after it. The cap is
// exactly the fair share, never a multiple of it, so early cubes cannot
// starve the tail of the set. Deterministic by construction: budgets
// count search nodes, never time.
const POOL_NODES = 280000000;
const CUBE_CAP = 35000000;
const FIRST_PROBE = 3000000;
const PROBE_NODES = 2000000;
const DEEP_PROBE = 4000000;

let cubeNodesUsed = 0;

function solveCube(facelets, nodeCap) {
  budget.used = 0;
  // Each of the six views may spend at most a sixth of the cube's
  // budget, so a view that keeps improving cannot starve the views
  // after it; a view that finishes early leaves its share unspent.
  const viewCap = Math.max(1000000, Math.floor(nodeCap / 6));
  let best = null;
  for (const rot of ROTATIONS) {
    const base = fromFacelets(rotateString(facelets, rot));
    if (base === null) continue; // a view that does not parse is skipped, not fatal
    for (const invert of [false, true]) {
      budget.limit = Math.min(nodeCap, budget.used + viewCap);
      variantBest = null;
      solveVariant(invert ? inverseCube(base) : base);
      if (variantBest !== null) {
        let mapped = invert ? invertSequence(variantBest) : variantBest;
        mapped = mapBackMoves(mapped, rot.back);
        if (best === null || mapped.length < best.length) best = mapped;
      }
      if (budget.used >= nodeCap) { cubeNodesUsed = budget.used; return best; }
    }
  }
  cubeNodesUsed = budget.used;
  return best;
}

// --------------------------------------------------------------------- main

const MOVE_NAME = [];
for (let f = 0; f < 6; f++) for (let p = 0; p < 3; p++) MOVE_NAME.push(FACES[f] + ['', '2', "'"][p]);

buildMoveTables();
buildPruningTables();

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
let poolLeft = POOL_NODES;
for (let k = 0; k < ids.length; k++) {
  const id = ids[k];
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  if (fromFacelets(facelets) === null) throw new Error(`${id}/cube.txt names no cube`);
  const fair = Math.floor(poolLeft / (ids.length - k));
  const cap = Math.min(CUBE_CAP, fair);
  const sol = solveCube(facelets, cap) ?? [];
  poolLeft -= cubeNodesUsed;
  if (poolLeft < 0) poolLeft = 0;
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), sol.map((m) => MOVE_NAME[m]).join(' ') + '\n');
}
