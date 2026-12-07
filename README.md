# Rubik's Cube solver — two-phase search with an improvement loop

`main.ts` (Node 22, no dependencies) reads every `/input/<id>/cube.txt` of a
set and writes `/output/<id>/solution.txt`: a move string in the half-turn
metric that solves the cube, as short as the search can make it.

## How it works

The solver is a Kociemba two-phase solver, extended with a bounded
improvement loop and multiple views of the cube:

1. **Phase 1** brings the cube into the subgroup G1 = <U, D, R2, F2, L2, B2>
   (all edges oriented, all corners oriented, the four slice edges in the
   middle slice), searching on the coordinates *twist* (3^7), *flip* (2^11)
   and *slice* (C(12,4)).
2. **Phase 2** solves the cube inside G1, searching on *corner permutation*
   (8!), *UD-edge permutation* (8!) and *slice position* (4!), using only
   the ten G1 moves.
3. **Improvement loop.** After a first solution (at most 21–25 moves), the
   solver probes for strictly shorter solutions, one bounded probe per
   length. A probe that runs out of nodes gets one deeper retry; only a
   probe that finishes the search, or a deeper retry that also fails,
   ends the chain. Failed phase-2 attempts are cached per view, so
   repeated phase-1 endpoints cost nothing.
4. **Six views.** Every cube is solved in the three choices of U/D axis —
   the original description plus the cube redescribed in frames turned
   about the F and R axes — times the cube and its inverse. The shortest
   solution found in any view, mapped back to the original cube, wins.
   The rotation maps are derived from the 3D coordinates of the 54
   facelets, so no hand-written permutation is needed.

All move tables and pruning tables are generated in memory at startup
(nothing large is committed): coordinate move tables from representative
cubie cubes, and pruning tables as breadth-first distances of the
projected coordinates (twist×slice, flip×slice, twist×flip,
corner-permutation×slice-position, edge-permutation×slice-position).
The twist×flip table is the extra bound that makes the phase-1 search
tight enough to spend its nodes on shorter solutions.

## Determinism and limits

Search budgets are **node counts, never the wall clock** — the set shares
one pool of 280M nodes, each cube may spend up to its fair share of what
is left (capped at 35M), and each of its six views at most a sixth of
that — and the program reads no clock, no environment and nothing
outside `/input` and `/output`, so two executions write byte-identical
answers. Move sequences are pruned with the standard same-axis canonical
ordering (opposite faces commute), and each candidate solution is
simplified across the phase boundary before its length is compared.

Typical behaviour on 16–18-move scrambles: solutions of 16–20 moves, the
whole set of ten answered in about 21 seconds of the 60-second wall.
