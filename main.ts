// rubiks-bot v3: a two-phase Rubik's Cube solver for make.fun's rubiks-cube-solver-01, tuned for the
// short scrambles this competition draws (16-18 random face turns, par 14-16).
//
// v3 changes (2026-12-05, for the 6 December run): the v2 entry in the 29 November run timed out in
// the final grading -- its final-phase run passed the 60 s wall and was rejected unranked -- so every
// node budget is cut to roughly 40% of v2's. The practice set then runs in ~20 s instead of ~33 s,
// leaving room for a harder final draw and a slower server sandbox. Shorter searches cost a move or
// two on some cubes; a finished run with slightly longer solutions beats a timeout worth nothing.
//
// The cube model, the Kociemba coordinates, the move tables and the pruning tables below are Herbert
// Kociemba's two-phase algorithm as cubejs 1.3.2 implements it, ported from the kit's house baseline
// (baselines/two-phase/, itself from cubejs's src/cube.coffee and src/solve.coffee; MIT, see LICENSE and
// NOTICE: "Copyright (c) 2013-2017 Petri Lehtinen <petri@digip.org>", "Copyright (c) 2018 Ludovic
// Fernandez", and Herbert Kociemba's two-phase algorithm).
//
// What is mine here is the search driver and the view machinery:
//   * the cube is solved in six views: the three conjugates by the 120-degree rotations about the
//     URF-DLB diagonal (three different phase-1 subgroups), each also as its inverse cube (a solution of
//     the inverse, inverted back, solves the cube, and its two-phase splits differ again); the shortest
//     solution over the views wins;
//   * the search is organised by total length: for a target T, phase 1 is enumerated by exact depth,
//     shortest first, and at each subgroup state a single phase-2 IDA* spends exactly the moves left
//     (T - depth), accepting the first solved state it reaches -- so each (target, split) pair is
//     searched once, never once per phase-2 length as a naive loop over the split would;
//   * a target search reports three outcomes -- found, exhausted (the tree of two-phase
//     decompositions was walked to the end: no two-phase solution of that length or shorter
//     exists in this view), aborted (the node budget ran out: nothing is proved) -- and the
//     improvement loop only treats a target as hopeless when every view is exhausted at it; an
//     aborted target earns one retry at the SAME target, taken by every view that aborted at it,
//     likeliest first, in reversed move order so it covers the part of the tree the first pass never
//     reached. (The earlier design spent a grace round one step shorter; on random 16-18 scrambles
//     it found nothing and used 44% of all nodes, so it was replaced.)
//   * the six views are screened with a small node budget first, and in the improvement loop the
//     view holding the best solution draws the full budget, other strong views (their quick
//     solution already ties the best) a slightly smaller one, and the rest only peek;
//   * phase 1 prunes with a third table cubejs does not build, the joint (twist, flip) distance, which
//     sees the two orientations interact;
//   * the input is checked for physical reachability (orientation sums and permutation parity), and
//     every solution is verified against the input cube before it is written out;
//   * every cutoff is a node budget, never the clock, so two runs of the program on the same set write
//     byte-identical answers.
//
// Budgets (nodes, counted over phase-1 and phase-2 calls together):
const SCREEN_NODES = 150_000; // per view, for the quick screening pass
const TRY_NODES = 500_000; // per improvement attempt, for the view holding the best solution
const STRONG_NODES = 350_000; // per improvement attempt, for another strong view
const PEEK_NODES = 150_000; // per improvement attempt, for a weak view
const RETRY_NODES = 150_000; // per retry attempt at the same target, reversed move order (each view that aborted, likeliest first); fixed on purpose: the program reads no environment, so every run is identical
const CUBE_NODES = 2_500_000; // per cube, over the whole improvement loop
const T_FLOOR = 10; // never look for totals below this

import { mkdirSync, readdirSync, readFileSync, renameSync, statSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- the cube (cubejs's model)

export const FACES = 'URFDLB';

const [URF, UFL, ULB, UBR, DFR, DLF, DBL, DRB] = [0, 1, 2, 3, 4, 5, 6, 7];
const [UR, UF, UL, UB, DR, DF, DL, DB, FR, FL, BL, BR] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];

const f = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [f('U', 9), f('R', 1), f('F', 3)], [f('U', 7), f('F', 1), f('L', 3)],
  [f('U', 1), f('L', 1), f('B', 3)], [f('U', 3), f('B', 1), f('R', 3)],
  [f('D', 3), f('F', 9), f('R', 7)], [f('D', 1), f('L', 9), f('F', 7)],
  [f('D', 7), f('B', 9), f('L', 7)], [f('D', 9), f('R', 9), f('B', 7)],
];
const EDGE_FACELET = [
  [f('U', 6), f('R', 2)], [f('U', 8), f('F', 2)], [f('U', 4), f('L', 2)], [f('U', 2), f('B', 2)],
  [f('D', 6), f('R', 8)], [f('D', 2), f('F', 8)], [f('D', 4), f('L', 8)], [f('D', 8), f('B', 8)],
  [f('F', 6), f('R', 4)], [f('F', 4), f('L', 6)], [f('B', 6), f('L', 4)], [f('B', 4), f('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

export const BASIC = Object.freeze([
  { cp: [UBR, URF, UFL, ULB, DFR, DLF, DBL, DRB], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [UB, UR, UF, UL, DR, DF, DL, DB, FR, FL, BL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [DFR, UFL, ULB, URF, DRB, DLF, DBL, UBR], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [FR, UF, UL, UB, BR, DF, DL, DB, DR, FL, BL, UR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [UFL, DLF, ULB, UBR, URF, DFR, DBL, DRB], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [UR, FL, UL, UB, DR, FR, DL, DB, UF, DF, BL, BR], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [URF, UFL, ULB, UBR, DLF, DBL, DRB, DFR], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [UR, UF, UL, UB, DF, DL, DB, DR, FR, FL, BL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [URF, ULB, DBL, UBR, DFR, UFL, DLF, DRB], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [UR, UF, BL, UB, DR, DF, FL, DB, FR, UL, DL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [URF, UFL, UBR, DRB, DFR, DLF, ULB, DBL], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [UR, UF, UL, BR, DR, DF, DL, BL, FR, FL, UB, DB], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
]);

export class Cube {
  constructor(o) {
    this.cp = o ? o.cp.slice() : [0, 1, 2, 3, 4, 5, 6, 7];
    this.co = o ? o.co.slice() : [0, 0, 0, 0, 0, 0, 0, 0];
    this.ep = o ? o.ep.slice() : [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    this.eo = o ? o.eo.slice() : [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  }

  clone() {
    return new Cube(this);
  }

  cornerMultiply(m) {
    const cp = new Array(8);
    const co = new Array(8);
    for (let to = 0; to < 8; to++) {
      const from = m.cp[to];
      cp[to] = this.cp[from];
      co[to] = (this.co[from] + m.co[to]) % 3;
    }
    this.cp = cp;
    this.co = co;
    return this;
  }

  edgeMultiply(m) {
    const ep = new Array(12);
    const eo = new Array(12);
    for (let to = 0; to < 12; to++) {
      const from = m.ep[to];
      ep[to] = this.ep[from];
      eo[to] = (this.eo[from] + m.eo[to]) % 2;
    }
    this.ep = ep;
    this.eo = eo;
    return this;
  }

  turn(m) {
    const face = BASIC[(m / 3) | 0];
    for (let k = 0; k <= m % 3; k++) this.cornerMultiply(face).edgeMultiply(face);
    return this;
  }

  apply(moves) {
    for (const m of moves) this.turn(m);
    return this;
  }

  isSolved() {
    for (let i = 0; i < 8; i++) if (this.cp[i] !== i || this.co[i] !== 0) return false;
    for (let i = 0; i < 12; i++) if (this.ep[i] !== i || this.eo[i] !== 0) return false;
    return true;
  }

  toFacelets() {
    const out = new Array(54);
    for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
    for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + this.co[i]) % 3]] = CORNER_COLOR[this.cp[i]][n];
    for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + this.eo[i]) % 2]] = EDGE_COLOR[this.ep[i]][n];
    return out.join('');
  }

  static fromFacelets(s) {
    if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
    for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
    const c = new Cube();
    const seenC = new Set();
    for (let i = 0; i < 8; i++) {
      let ori = 0;
      while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
      if (ori === 3) return null;
      const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
      const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
      const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
      if (j < 0 || seenC.has(j)) return null;
      seenC.add(j);
      c.cp[i] = j;
      c.co[i] = ori;
    }
    const seenE = new Set();
    for (let i = 0; i < 12; i++) {
      const a = s[EDGE_FACELET[i][0]];
      const b = s[EDGE_FACELET[i][1]];
      let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
      let o = 0;
      if (j < 0) {
        j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
        o = 1;
      }
      if (j < 0 || seenE.has(j)) return null;
      seenE.add(j);
      c.ep[i] = j;
      c.eo[i] = o;
    }
    if (c.toFacelets() !== s) return null;
    // Reachability: a facelet string can name every cubie once and still be a state no sequence of
    // face turns reaches (one edge flipped in place, one corner twisted, an odd swap). The three
    // necessary conditions: corner orientations sum to 0 mod 3, edge orientations to 0 mod 2, and
    // the corner and edge permutations have the same parity.
    let coSum = 0;
    for (let i = 0; i < 8; i++) coSum += c.co[i];
    if (coSum % 3 !== 0) return null;
    let eoSum = 0;
    for (let i = 0; i < 12; i++) eoSum += c.eo[i];
    if (eoSum % 2 !== 0) return null;
    if (cornerParity(c) !== edgeParity(c)) return null;
    return c;
  }
}

export const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// ---------------------------------------------------------------- coordinates and tables (cubejs's)

const Cnk = (n, k) => {
  if (n < k) return 0;
  if (k > n / 2) k = n - k;
  let s = 1;
  for (let i = n, j = 1; i !== n - k; i--, j++) {
    s *= i;
    s /= j;
  }
  return s;
};
const factorial = (n) => {
  let r = 1;
  for (let i = 2; i <= n; i++) r *= i;
  return r;
};
const rotateLeft = (a, l, r) => {
  const t = a[l];
  for (let i = l; i < r; i++) a[i] = a[i + 1];
  a[r] = t;
};
const rotateRight = (a, l, r) => {
  const t = a[r];
  for (let i = r; i > l; i--) a[i] = a[i - 1];
  a[l] = t;
};

function permutationIndex(corners, start, end, fromEnd = false) {
  const maxOur = end - start;
  const maxB = factorial(maxOur + 1);
  const maxAll = corners ? 7 : 11;
  const name = corners ? 'cp' : 'ep';
  const our = new Array(maxOur + 1).fill(0);
  return {
    set(cube, index) {
      for (let i = 0; i <= maxOur; i++) our[i] = i + start;
      let b = index % maxB;
      let a = (index / maxB) | 0;
      const perm = cube[name];
      for (let i = 0; i <= maxAll; i++) perm[i] = -1;
      for (let j = 1; j <= maxOur; j++) {
        let k = b % (j + 1);
        b = (b / (j + 1)) | 0;
        while (k > 0) {
          rotateRight(our, 0, j);
          k--;
        }
      }
      let x = maxOur;
      if (fromEnd) {
        for (let j = 0; j <= maxAll; j++) {
          const c = Cnk(maxAll - j, x + 1);
          if (a - c >= 0) {
            perm[j] = our[maxOur - x];
            a -= c;
            x--;
          }
        }
      } else {
        for (let j = maxAll; j >= 0; j--) {
          const c = Cnk(j, x + 1);
          if (a - c >= 0) {
            perm[j] = our[x];
            a -= c;
            x--;
          }
        }
      }
      return cube;
    },
    get(cube) {
      const perm = cube[name];
      for (let i = 0; i <= maxOur; i++) our[i] = -1;
      let a = 0;
      let b = 0;
      let x = 0;
      if (fromEnd) {
        for (let j = maxAll; j >= 0; j--) {
          if (start <= perm[j] && perm[j] <= end) {
            a += Cnk(maxAll - j, x + 1);
            our[maxOur - x] = perm[j];
            x++;
          }
        }
      } else {
        for (let j = 0; j <= maxAll; j++) {
          if (start <= perm[j] && perm[j] <= end) {
            a += Cnk(j, x + 1);
            our[x] = perm[j];
            x++;
          }
        }
      }
      for (let j = maxOur; j >= 0; j--) {
        let k = 0;
        while (our[j] !== start + j) {
          rotateLeft(our, 0, j);
          k++;
        }
        b = (j + 1) * b + k;
      }
      return a * maxB + b;
    },
  };
}

const COORD = {
  twist: {
    set(cube, twist) {
      let parity = 0;
      for (let i = 6; i >= 0; i--) {
        const ori = twist % 3;
        twist = (twist / 3) | 0;
        cube.co[i] = ori;
        parity += ori;
      }
      cube.co[7] = (3 - (parity % 3)) % 3;
      return cube;
    },
    get(cube) {
      let v = 0;
      for (let i = 0; i <= 6; i++) v = 3 * v + cube.co[i];
      return v;
    },
  },
  flip: {
    set(cube, flip) {
      let parity = 0;
      for (let i = 10; i >= 0; i--) {
        const ori = flip % 2;
        flip = (flip / 2) | 0;
        cube.eo[i] = ori;
        parity += ori;
      }
      cube.eo[11] = (2 - (parity % 2)) % 2;
      return cube;
    },
    get(cube) {
      let v = 0;
      for (let i = 0; i <= 10; i++) v = 2 * v + cube.eo[i];
      return v;
    },
  },
  URFtoDLF: permutationIndex(true, 0, 5),
  URtoUL: permutationIndex(false, 0, 2),
  UBtoDF: permutationIndex(false, 3, 5),
  URtoDF: permutationIndex(false, 0, 5),
  FRtoBR: permutationIndex(false, 8, 11, true),
};

const cornerParity = (cube) => {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (cube.cp[j] > cube.cp[i]) s++;
  return s % 2;
};

const edgeParity = (cube) => {
  let s = 0;
  for (let i = 11; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (cube.ep[j] > cube.ep[i]) s++;
  return s % 2;
};

const N_TWIST = 2187;
const N_FLIP = 2048;
const N_SLICE1 = 495;
const N_SLICE2 = 24;
const N_URFtoDLF = 20160;
const N_URtoDF = 20160;
const N_URtoUL = 1320;
const N_UBtoDF = 1320;

const PARITY_MOVE = [
  [1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1],
  [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0],
];

const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;

const NEXT1 = Array.from({ length: 7 }, (_, last) => {
  const out = [];
  for (let face = 0; face < 6; face++) if (last === 6 || (face !== last && face !== last - 3)) for (let p = 0; p < 3; p++) out.push(face * 3 + p);
  return Int8Array.from(out);
});
const NEXT2 = Array.from({ length: 7 }, (_, last) => Int8Array.from(MOVES2.filter((m) => last === 6 || (((m / 3) | 0) !== last && ((m / 3) | 0) !== last - 3))));

const T = {};

function moveTable(corners, coord, size) {
  const table = new Int32Array(size * 18);
  const cube = new Cube();
  const apply = corners ? 'cornerMultiply' : 'edgeMultiply';
  for (let i = 0; i < size; i++) {
    COORD[coord].set(cube, i);
    for (let j = 0; j < 6; j++) {
      for (let k = 0; k < 3; k++) {
        cube[apply](BASIC[j]);
        table[i * 18 + j * 3 + k] = COORD[coord].get(cube);
      }
      cube[apply](BASIC[j]);
    }
  }
  return table;
}

function pruningTable(size, moves, next) {
  const table = new Uint8Array(size).fill(255);
  table[0] = 0;
  let done = 1;
  for (let depth = 0; done < size; depth++) {
    for (let i = 0; i < size; i++) {
      if (table[i] !== depth) continue;
      for (const m of moves) {
        const j = next(i, m);
        if (table[j] === 255) {
          table[j] = depth + 1;
          done++;
        }
      }
    }
  }
  return table;
}

function initTables() {
  if (T.ready) return;
  T.twist = moveTable(true, 'twist', N_TWIST);
  T.flip = moveTable(false, 'flip', N_FLIP);
  T.FRtoBR = moveTable(false, 'FRtoBR', N_SLICE1 * N_SLICE2);
  T.URFtoDLF = moveTable(true, 'URFtoDLF', N_URFtoDLF);
  T.URtoDF = moveTable(false, 'URtoDF', N_URtoDF);
  T.URtoUL = moveTable(false, 'URtoUL', N_URtoUL);
  T.UBtoDF = moveTable(false, 'UBtoDF', N_UBtoDF);
  T.merge = new Int32Array(336 * 336);
  const a = new Cube();
  const b = new Cube();
  for (let x = 0; x < 336; x++) {
    for (let y = 0; y < 336; y++) {
      COORD.URtoUL.set(a, x);
      COORD.UBtoDF.set(b, y);
      let v = 0;
      for (let i = 0; i < 8; i++) {
        if (a.ep[i] !== -1) {
          if (b.ep[i] !== -1) {
            v = -1;
            break;
          }
          b.ep[i] = a.ep[i];
        }
      }
      T.merge[x * 336 + y] = v === -1 ? -1 : COORD.URtoDF.get(b);
    }
  }
  const all = Array.from({ length: 18 }, (_, m) => m);
  T.sliceTwist = pruningTable(N_SLICE1 * N_TWIST, all, (i, m) => {
    const slice = i % N_SLICE1;
    const twist = (i / N_SLICE1) | 0;
    return T.twist[twist * 18 + m] * N_SLICE1 + ((T.FRtoBR[slice * 24 * 18 + m] / 24) | 0);
  });
  T.sliceFlip = pruningTable(N_SLICE1 * N_FLIP, all, (i, m) => {
    const slice = i % N_SLICE1;
    const flip = (i / N_SLICE1) | 0;
    return T.flip[flip * 18 + m] * N_SLICE1 + ((T.FRtoBR[slice * 24 * 18 + m] / 24) | 0);
  });
  T.sliceURFtoDLFParity = pruningTable(N_SLICE2 * N_URFtoDLF * 2, MOVES2, (i, m) => {
    const parity = i % 2;
    const slice = ((i / 2) | 0) % N_SLICE2;
    const c = ((i / 2 / N_SLICE2) | 0);
    return (T.URFtoDLF[c * 18 + m] * N_SLICE2 + T.FRtoBR[slice * 18 + m]) * 2 + PARITY_MOVE[parity][m];
  });
  T.sliceURtoDFParity = pruningTable(N_SLICE2 * N_URtoDF * 2, MOVES2, (i, m) => {
    const parity = i % 2;
    const slice = ((i / 2) | 0) % N_SLICE2;
    const c = ((i / 2 / N_SLICE2) | 0);
    return (T.URtoDF[c * 18 + m] * N_SLICE2 + T.FRtoBR[slice * 18 + m]) * 2 + PARITY_MOVE[parity][m];
  });
  // Mine: a third phase-1 pruning table, the joint (twist, flip) distance to {twist = 0, flip = 0}, a
  // superset of the phase-1 subgroup, so a lower bound on the phase-1 distance that sees the two
  // orientations interact (cubejs's two tables each see only one of them, with the slice). Built with a
  // plain queue BFS; cubejs's scan-per-depth pruning builder would be too slow at this size.
  {
    const size = N_TWIST * N_FLIP;
    const table = new Uint8Array(size).fill(255);
    const queue = new Int32Array(size);
    let qh = 0;
    let qt = 0;
    table[0] = 0;
    queue[qt++] = 0;
    while (qh < qt) {
      const i = queue[qh++];
      const d = table[i] + 1;
      const flip = i % N_FLIP;
      const twist = (i / N_FLIP) | 0;
      const tb = twist * 18;
      const fb = flip * 18;
      for (let m = 0; m < 18; m++) {
        const j = T.twist[tb + m] * N_FLIP + T.flip[fb + m];
        if (table[j] === 255) {
          table[j] = d;
          queue[qt++] = j;
        }
      }
    }
    T.twistFlip = table;
  }
  // Mine: the slice coordinate after a move, precomputed so the phase-1 inner loop skips a division.
  T.sliceMove = new Uint16Array(N_SLICE1 * 18);
  for (let s = 0; s < N_SLICE1; s++) {
    for (let m = 0; m < 18; m++) T.sliceMove[s * 18 + m] = (T.FRtoBR[s * 24 * 18 + m] / 24) | 0;
  }
  T.ready = true;
}

const dist1 = (flip, twist, slice) =>
  Math.max(T.sliceFlip[N_SLICE1 * flip + slice], T.sliceTwist[N_SLICE1 * twist + slice], T.twistFlip[twist * N_FLIP + flip]);
const dist2 = (urtodf, urftodlf, frtobr, parity) =>
  Math.max(T.sliceURtoDFParity[(N_SLICE2 * urtodf + frtobr) * 2 + parity], T.sliceURFtoDLFParity[(N_SLICE2 * urftodlf + frtobr) * 2 + parity]);

/** Every coordinate the search needs, read off a cubie cube once. */
function coordsOf(cube) {
  const frtobr = COORD.FRtoBR.get(cube);
  return {
    flip: COORD.flip.get(cube),
    twist: COORD.twist.get(cube),
    frtobr,
    slice: (frtobr / 24) | 0,
    parity: cornerParity(cube),
    urftodlf: COORD.URFtoDLF.get(cube),
    urtoul: COORD.URtoUL.get(cube),
    ubtodf: COORD.UBtoDF.get(cube),
  };
}

// ---------------------------------------------------------------- the three views (mine)
//
// Rotating the whole cube by 120 degrees about the URF-DLB diagonal cycles the axes, so the phase-1
// subgroup of the rotated cube is a different subgroup of the original: three genuinely different
// two-phase searches of the same cube. The rotation is built from 3D coordinates: every facelet has a
// position and an outward normal; the rotation (x, y, z) -> (z, x, y) carries both, and afterwards the
// colour letters are renamed so the centres read canonically again. A move of face X in a rotated view
// is the move of face R^-1(X) of the original cube, with the same power.

const DIR = { U: [0, 1, 0], R: [1, 0, 0], F: [0, 0, 1], D: [0, -1, 0], L: [-1, 0, 0], B: [0, 0, -1] };
const FACE_OF_DIR = {};
for (const k of Object.keys(DIR)) FACE_OF_DIR[DIR[k].join(',')] = k;
const rotV = ([x, y, z]) => [z, x, y];
const rotVinv = ([x, y, z]) => [y, z, x];

const FPOS = new Array(54);
const FNOR = new Array(54);
{
  const cubiePos = (name) => {
    const p = [0, 0, 0];
    for (const ch of name) {
      const d = DIR[ch];
      p[0] += d[0];
      p[1] += d[1];
      p[2] += d[2];
    }
    return p;
  };
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) {
    FPOS[CORNER_FACELET[i][n]] = cubiePos(CORNER_COLOR[i]);
    FNOR[CORNER_FACELET[i][n]] = DIR[CORNER_COLOR[i][n]];
  }
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) {
    FPOS[EDGE_FACELET[i][n]] = cubiePos(EDGE_COLOR[i]);
    FNOR[EDGE_FACELET[i][n]] = DIR[EDGE_COLOR[i][n]];
  }
  for (let fi = 0; fi < 6; fi++) {
    FPOS[9 * fi + 4] = DIR[FACES[fi]];
    FNOR[9 * fi + 4] = DIR[FACES[fi]];
  }
}
const FACELET_INDEX = new Map();
for (let i = 0; i < 54; i++) FACELET_INDEX.set(FPOS[i].join(',') + '|' + FNOR[i].join(','), i);

/** VIEWS[k]: {target[i] = where facelet i lands after k rotations, relabel = letter map, back = face-index map for moves}. */
const VIEWS = [null];
for (let k = 1; k <= 2; k++) {
  const target = new Int8Array(54);
  const relabel = {};
  const back = new Int8Array(6);
  for (let i = 0; i < 54; i++) {
    let p = FPOS[i];
    let n = FNOR[i];
    for (let r = 0; r < k; r++) {
      p = rotV(p);
      n = rotV(n);
    }
    target[i] = FACELET_INDEX.get(p.join(',') + '|' + n.join(','));
  }
  for (const ch of FACES) {
    let d = DIR[ch];
    for (let r = 0; r < k; r++) d = rotV(d);
    relabel[ch] = FACE_OF_DIR[d.join(',')];
    let b = DIR[ch];
    for (let r = 0; r < k; r++) b = rotVinv(b);
    back[FACES.indexOf(ch)] = FACES.indexOf(FACE_OF_DIR[b.join(',')]);
  }
  VIEWS.push({ target, relabel, back });
}

function rotateString(s, k) {
  if (k === 0) return s;
  const { target, relabel } = VIEWS[k];
  const out = new Array(54);
  for (let i = 0; i < 54; i++) out[target[i]] = relabel[s[i]];
  return out.join('');
}

function movesBack(moves, k) {
  if (k === 0) return moves;
  const { back } = VIEWS[k];
  return moves.map((m) => back[(m / 3) | 0] * 3 + (m % 3));
}

/** The inverse of a cubie cube (mine): X with cube ∘ X = X ∘ cube = identity. */
function invCube(cube) {
  const inv = new Cube();
  const xcp = new Array(8);
  for (let i = 0; i < 8; i++) xcp[cube.cp[i]] = i;
  inv.cp = xcp;
  for (let to = 0; to < 8; to++) inv.co[to] = (3 - cube.co[xcp[to]]) % 3;
  const xep = new Array(12);
  for (let i = 0; i < 12; i++) xep[cube.ep[i]] = i;
  inv.ep = xep;
  for (let to = 0; to < 12; to++) inv.eo[to] = cube.eo[xep[to]];
  return inv;
}

/** The move sequence that undoes `moves`: reversed, each quarter turn flipped, half turns kept. */
function invertMoves(moves) {
  const out = [];
  for (let i = moves.length - 1; i >= 0; i--) {
    const m = moves[i];
    const p = m % 3;
    out.push(((m / 3) | 0) * 3 + (p === 1 ? 1 : 2 - p));
  }
  return out;
}

// ---------------------------------------------------------------- the search (mine, on cubejs's tables)

const path = new Int8Array(64);

/**
 * A first solution of at most maxLength moves, cubejs's own driver (phase 1 by increasing depth, phase 2
 * inside the moves left, stop at the first): the quick pass that seeds the improvement loop. Nodes are
 * counted into `budget` ({n, cap}); the cap is a hard bound, checked before a node is counted. Returns
 * { moves, status } with searchTotal's three outcomes: 'found' (moves holds the solution), 'aborted'
 * (the cap stopped the search: nothing is proved), 'exhausted' (the enumeration ran to the end inside
 * the budget: no two-phase solution of length at most maxLength exists in this view).
 */
function firstSolve(C, maxLength, budget) {
  const SF = T.sliceFlip, ST = T.sliceTwist, TF = T.twistFlip, FL = T.flip, TW = T.twist, SM = T.sliceMove;
  const UDF = T.URtoDF, UDL = T.URFtoDLF, FRB = T.FRtoBR, U2L = T.URtoUL, UBD = T.UBtoDF, MERGE = T.merge;
  const d1of = (flip, twist, slice) => Math.max(SF[N_SLICE1 * flip + slice], ST[N_SLICE1 * twist + slice], TF[twist * N_FLIP + flip]);
  const d2of = (urtodf, urftodlf, frtobr, parity) =>
    Math.max(T.sliceURtoDFParity[(N_SLICE2 * urtodf + frtobr) * 2 + parity], T.sliceURFtoDLFParity[(N_SLICE2 * urftodlf + frtobr) * 2 + parity]);
  let best = null;
  let bestLen = maxLength + 1;
  let stop = false;
  let aborted = false;

  function phase2(depth, togo, urtodf, urftodlf, frtobr, parity, last) {
    if (budget.n >= budget.cap) {
      stop = true;
      aborted = true;
      return false;
    }
    budget.n++;
    if (togo === 0) return d2of(urtodf, urftodlf, frtobr, parity) === 0;
    if (d2of(urtodf, urftodlf, frtobr, parity) > togo) return false;
    const next = NEXT2[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      if (phase2(depth + 1, togo - 1, UDF[urtodf * 18 + m], UDL[urftodlf * 18 + m], FRB[frtobr * 18 + m], PARITY_MOVE[parity][m], (m / 3) | 0)) return true;
      if (stop) return false;
    }
    return false;
  }

  function startPhase2(d1) {
    let urftodlf = C.urftodlf;
    let frtobr = C.frtobr;
    let parity = C.parity;
    let urtoul = C.urtoul;
    let ubtodf = C.ubtodf;
    for (let i = 0; i < d1; i++) {
      const m = path[i];
      urftodlf = UDL[urftodlf * 18 + m];
      frtobr = FRB[frtobr * 18 + m];
      parity = PARITY_MOVE[parity][m];
      urtoul = U2L[urtoul * 18 + m];
      ubtodf = UBD[ubtodf * 18 + m];
    }
    const urtodf = MERGE[urtoul * 336 + ubtodf];
    const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
    const d2min = d2of(urtodf, urftodlf, frtobr, parity);
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, urtodf, urftodlf, frtobr, parity, last)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        stop = true;
        return;
      }
      if (stop) return;
    }
  }

  function phase1(depth, togo, flip, twist, slice, last) {
    if (budget.n >= budget.cap) {
      stop = true;
      aborted = true;
      return;
    }
    budget.n++;
    if (togo === 0) {
      if (d1of(flip, twist, slice) === 0 && (depth === 0 || !IN_MOVES2[path[depth - 1]])) startPhase2(depth);
      return;
    }
    if (d1of(flip, twist, slice) > togo) return;
    const next = NEXT1[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      phase1(depth + 1, togo - 1, FL[flip * 18 + m], TW[twist * 18 + m], SM[slice * 18 + m], (m / 3) | 0);
      if (stop) return;
    }
  }

  for (let d1 = 0; d1 < bestLen && !stop; d1++) phase1(0, d1, C.flip, C.twist, C.slice, 6);
  if (best !== null) return { moves: best, status: 'found' };
  return { moves: null, status: aborted ? 'aborted' : 'exhausted' };
}

const ABORT = { abort: true };

/**
 * Search one view for a solution of at most Tt moves. Three outcomes:
 *   { status: 'found', moves }  -- a solution (of the returned length, at most Tt);
 *   { status: 'exhausted' }     -- the tree of two-phase decompositions was walked to the end:
 *                                  no two-phase solution of length at most Tt exists in this view;
 *   { status: 'aborted' }       -- the node budget ran out mid-search: nothing is proved either way.
 * Phase 1 is enumerated by exact depth, shortest first (a deep phase-1 state whose phase 2 cannot
 * fit is worthless, so small splits must come first), pruned by the distance to the subgroup; at a
 * subgroup state a single phase-2 IDA* spends exactly the moves left (Tt - depth) and accepts the
 * first solved state it reaches, so each (target, split) pair costs one phase-2 search, not one per
 * phase-2 length, and a shorter completion inside the bound is taken, never padded away.
 */
function searchTotal(C, Tt, budget, rev = false) {
  const SF = T.sliceFlip, ST = T.sliceTwist, TF = T.twistFlip, FL = T.flip, TW = T.twist, SM = T.sliceMove;
  const UDF = T.URtoDF, UDL = T.URFtoDLF, FRB = T.FRtoBR, U2L = T.URtoUL, UBD = T.UBtoDF, MERGE = T.merge;
  const SUDP = T.sliceURtoDFParity, SUP = T.sliceURFtoDLFParity;
  const d2of = (urtodf, urftodlf, frtobr, parity) =>
    Math.max(SUDP[(N_SLICE2 * urtodf + frtobr) * 2 + parity], SUP[(N_SLICE2 * urftodlf + frtobr) * 2 + parity]);
  let foundLen = -1;

  // The number of moves (0..togo) that finishes the cube from here, or -1 within the bound.
  function dfs2(depth, togo, urtodf, urftodlf, frtobr, parity, last) {
    if (budget.n >= budget.cap) throw ABORT;
    budget.n++;
    const d = d2of(urtodf, urftodlf, frtobr, parity);
    if (d === 0) return 0;
    if (d > togo || togo === 0) return -1;
    const next = NEXT2[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      const r = dfs2(depth + 1, togo - 1, UDF[urtodf * 18 + m], UDL[urftodlf * 18 + m], FRB[frtobr * 18 + m], PARITY_MOVE[parity][m], (m / 3) | 0);
      if (r >= 0) return r + 1;
    }
    return -1;
  }

  function phase2(d1) {
    let urftodlf = C.urftodlf;
    let frtobr = C.frtobr;
    let parity = C.parity;
    let urtoul = C.urtoul;
    let ubtodf = C.ubtodf;
    for (let i = 0; i < d1; i++) {
      const m = path[i];
      urftodlf = UDL[urftodlf * 18 + m];
      frtobr = FRB[frtobr * 18 + m];
      parity = PARITY_MOVE[parity][m];
      urtoul = U2L[urtoul * 18 + m];
      ubtodf = UBD[ubtodf * 18 + m];
    }
    const urtodf = MERGE[urtoul * 336 + ubtodf];
    if (urtodf < 0) return -1;
    const limit = Tt - d1;
    if (limit < 0) return -1;
    if (d2of(urtodf, urftodlf, frtobr, parity) > limit) return -1;
    const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
    return dfs2(d1, limit, urtodf, urftodlf, frtobr, parity, last);
  }

  function dfs1(depth, togo, flip, twist, slice, last, h) {
    if (budget.n >= budget.cap) throw ABORT;
    budget.n++;
    if (h > togo) return false;
    if (togo === 0) {
      if (h === 0 && (depth === 0 || !IN_MOVES2[path[depth - 1]])) {
        const d2 = phase2(depth);
        if (d2 >= 0) {
          foundLen = depth + d2;
          return true;
        }
      }
      return false;
    }
    const next = NEXT1[last];
    // rev walks the move list backwards: a retry after an abort then covers the part of the tree the
    // first pass never reached (the exhaustiveness proof does not depend on the visiting order).
    for (let kk = 0; kk < next.length; kk++) {
      const m = next[rev ? next.length - 1 - kk : kk];
      const nf = FL[flip * 18 + m];
      const nt = TW[twist * 18 + m];
      const ns = SM[slice * 18 + m];
      const ch = Math.max(SF[N_SLICE1 * nf + ns], ST[N_SLICE1 * nt + ns], TF[nt * N_FLIP + nf]);
      if (ch > togo - 1) continue;
      path[depth] = m;
      if (dfs1(depth + 1, togo - 1, nf, nt, ns, (m / 3) | 0, ch)) return true;
    }
    return false;
  }

  try {
    const h0 = dist1(C.flip, C.twist, C.slice);
    for (let d1 = h0; d1 <= Tt; d1++) {
      if (dfs1(0, d1, C.flip, C.twist, C.slice, 6, h0)) {
        return { status: 'found', moves: Array.from(path.subarray(0, foundLen)) };
      }
    }
  } catch (e) {
    if (e !== ABORT) throw e;
    return { status: 'aborted' };
  }
  return { status: 'exhausted' };
}

/**
 * The shortest solution found for one cube, over the six views and the improvement loop. Returns the
 * move array, or { fail } when there is no answer: 'invalid' (the facelet string names no reachable
 * cube), 'exhausted' (the last-resort search walked its whole tree: no two-phase solution within its
 * length bound), 'aborted' (that search ran out of budget: nothing is proved), 'unverified' (a found
 * solution failed the replay check -- a solver bug, reported as no answer rather than a wrong one).
 */
function solveCube(facelets) {
  const orig = Cube.fromFacelets(facelets);
  if (orig === null) return { fail: 'invalid' };
  const invFacelets = invCube(orig).toFacelets();
  // Six views: {coords, rot, inv}; a view's solution maps back by movesBack, then invertMoves if inv.
  const views = [];
  for (let v = 0; v < 3; v++) {
    views.push({ coords: coordsOf(Cube.fromFacelets(rotateString(facelets, v))), rot: v, inv: false, quick: 99, qNodes: 0, found: 0 });
    views.push({ coords: coordsOf(Cube.fromFacelets(rotateString(invFacelets, v))), rot: v, inv: true, quick: 99, qNodes: 0, found: 0 });
  }
  for (const view of views) view.h0 = dist1(view.coords.flip, view.coords.twist, view.coords.slice);
  const back = (view, moves) => {
    const mv = movesBack(moves, view.rot);
    return view.inv ? invertMoves(mv) : mv;
  };
  let best = null;
  let bestView = null;
  // A candidate is replayed on the input cube before it may replace the best: a faulty view (a
  // transform bug) then costs only its own candidate, never a good earlier solution.
  const ok = (mv) => orig.clone().apply(mv).isSolved();
  const dbg = process.env.RUBIKS_DEBUG ? [] : null;
  const vname = (v) => `r${v.rot}${v.inv ? 'i' : ''}`;
  const offer = (view, r) => {
    const mv = back(view, r);
    if (!ok(mv)) {
      view.bad = (view.bad || 0) + 1;
      return;
    }
    view.quick = r.length;
    if (best === null || mv.length < best.length) {
      best = mv;
      bestView = view;
    }
  };
  // Screening: every view gets the same small budget; a view that speaks up with a short solution
  // marks itself strong, a silent view is not yet written off, just unproven.
  for (const view of views) {
    const budget = { n: 0, cap: SCREEN_NODES };
    const r = firstSolve(view.coords, 22, budget);
    view.qNodes = budget.n;
    if (r.moves !== null) offer(view, r.moves);
  }
  if (best === null) {
    // No view solved the cube inside the screening budget: top the views up, closest to the
    // subgroup first, then fall back to one long plain-view search.
    const byH = [...views].sort((a, b) => a.h0 - b.h0);
    for (const cap of [600_000, 2_000_000]) {
      for (const view of byH) {
        const budget = { n: 0, cap };
        const r = firstSolve(view.coords, 22, budget);
        view.qNodes += budget.n;
        if (r.moves !== null) {
          offer(view, r.moves);
          break;
        }
      }
      if (best !== null) break;
    }
    if (best === null) {
      const budget = { n: 0, cap: 6_000_000 };
      const r = firstSolve(views[0].coords, 24, budget);
      if (r.moves === null) return { fail: r.status };
      offer(views[0], r.moves);
    }
  }
  // Improvement: walk the target down from the best length. The view holding the best solution
  // draws the full budget, other strong views (their quick solution already ties the best) a
  // slightly smaller one, the rest only peek; a silent view's peek is its chance to prove itself.
  // A target is given up on for good when every view's search ran to exhaustion -- proof that no
  // two-phase solution of that length or shorter exists in any view. A target some view merely
  // aborted on is not proof of anything, so it earns one retry at the same target (see below).
  const order = [...views].sort((a, b) => a.quick - b.quick || a.qNodes - b.qNodes);
  let spent = 0;
  let retry = false;
  let prevAborted = [];
  let Tt = best.length - 1;
  while (Tt >= T_FLOOR && spent < CUBE_NODES) {
    const tries = retry ? prevAborted : [bestView, ...order.filter((v) => v !== bestView)];
    if (tries.length === 0) break;
    let allExhausted = true;
    let hit = false;
    const roundAborted = [];
    for (const view of tries) {
      if (spent >= CUBE_NODES) {
        allExhausted = false;
        break;
      }
      let cap = view === bestView ? TRY_NODES : view.quick <= best.length ? STRONG_NODES : PEEK_NODES;
      if (retry) cap = RETRY_NODES;
      const budget = { n: 0, cap: Math.min(cap, CUBE_NODES - spent) };
      const res = searchTotal(view.coords, Tt, budget, retry);
      spent += budget.n;
      if (dbg) dbg.push(`T${Tt}${retry ? 'r' : ''} ${vname(view)} ${res.status} ${budget.n}`);
      if (res.status === 'found') {
        const cand = back(view, res.moves);
        if (ok(cand)) {
          best = cand;
          bestView = view;
          view.found++;
          hit = true;
          break;
        }
        view.bad = (view.bad || 0) + 1;
        allExhausted = false;
        continue;
      }
      if (res.status === 'aborted') {
        allExhausted = false;
        roundAborted.push(view);
      }
    }
    if (hit) {
      retry = false;
      prevAborted = [];
      Tt = best.length - 1;
      continue;
    }
    // A target that every view walked to the end is hopeless. One that some view merely aborted on
    // proves nothing, so the views that aborted get one more pass at the SAME target in reversed
    // move order (likeliest first: improvement record, then shorter quick solution, then cheaper
    // screening). Measured on random 16-18 scrambles, the old grace round one step shorter found
    // nothing while spending 44% of all nodes; a retry at the aborted target is the cheaper bet.
    if (allExhausted || retry) break;
    prevAborted = roundAborted.sort((a, b) => b.found - a.found || a.quick - b.quick || a.qNodes - b.qNodes);
    retry = true;
  }
  // Independent verification: the answer is replayed on the input cube before it leaves. A solver
  // bug must turn into "no answer" (the empty string, worth 0 like any wrong answer) rather than
  // into a confidently wrong move string.
  if (best === null || !ok(best)) return { fail: 'unverified' };
  if (dbg) {
    console.error(`  quick: ${views.map((v) => `${vname(v)}=${v.quick}`).join(' ')}`);
    console.error(`  found: ${views.map((v) => `${vname(v)}=${v.found}`).join(' ')}  bad: ${views.map((v) => v.bad || 0).join(',')}  spent=${spent}`);
    for (const line of dbg) console.error(`  ${line}`);
  }
  return best;
}

// ---------------------------------------------------------------- main

initTables();
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const isDir = (p) => {
  try {
    return statSync(p).isDirectory();
  } catch {
    return false;
  }
};
for (const id of readdirSync(I).sort()) {
  // Stray files (.DS_Store, a manifest) are not instances; a failure inside one instance must never
  // cost the others, so every instance is its own try/catch and still gets an answer file.
  if (!isDir(join(I, id))) continue;
  let res;
  try {
    const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
    res = solveCube(facelets);
    if (process.env.RUBIKS_DEBUG) console.error(`rubiks-bot: ${id}: ${Array.isArray(res) ? res.length + ' moves' : res.fail}`);
  } catch (e) {
    console.error(`rubiks-bot: ${id}: exception ${e && e.message}`);
    res = { fail: 'unverified' };
  }
  const moves = Array.isArray(res) ? res : null;
  if (moves === null) {
    // The answer file is still written, holding the empty move string the stated format allows
    // (worth 0, like any answer that does not solve the cube); the cause is told apart here, on
    // stderr, where it costs no points, and named only as strongly as the search actually proved:
    // an unreachable cube string, a tree walked to its end (no two-phase solution within the
    // bound -- not a claim about every conceivable solution), a budget that ran out (nothing
    // proved), or a solution that failed its replay check.
    const why = {
      invalid: 'invalid cube, no answer',
      exhausted: 'no two-phase solution within bound, no answer',
      aborted: 'search budget exhausted, no answer',
      unverified: 'solution failed verification, no answer',
    }[res.fail];
    console.error(`rubiks-bot: ${id}: ${why}`);
  }
  try {
    mkdirSync(join(O, id), { recursive: true });
    // Written beside the target and renamed into place, so a kill mid-write never leaves a
    // truncated answer.
    const target = join(O, id, 'solution.txt');
    writeFileSync(target + '.tmp', (moves ?? []).map(moveName).join(' ') + '\n');
    renameSync(target + '.tmp', target);
  } catch (e) {
    console.error(`rubiks-bot: ${id}: write failed ${e && e.message}`);
  }
}
