# Cube dismantling conjectures of Barát and Wanless are false, in Lean 4

J. Barát and I. M. Wanless, [*A cube dismantling problem related to bootstrap
percolation*](https://arxiv.org/abs/2603.23913) (arXiv:2603.23913), study the following process
on the cuboid `C(a,b,c)` of `abc` unit cubes. A *move* removes a unit cube that has exactly three
face-neighbours among the cubes still present. A *solution* is a set of pairwise non-adjacent
cubes of the extremal size `(ab+bc+ca)/3` (in the cube `[n]³`: `n²` cubes) that can be reached
from the full cuboid by moves. `s₃(n)` is the least total size of the three orthogonal projections
of a solution in `[n]³`.

The paper states two conjectures:

- **§5** (posed by Barát, Korondi and Varga, 2011): `s₃(n) ≥ n² + 6n − 4` for all `n`.
- **§8**: there is a solution for `C(2,2,k)` iff `k = 5`, for `C(2,3,k)` iff `k = 6`, and for
  `C(3,3,k)` iff `k` is odd or `k = 4`.

This repository proves that the first conjecture and the `C(3,3,k)` and `C(2,3,k)` clauses of the
second are false:

- `CubeDismantling.s3_conjecture_false`: the bound `s₃(n) ≥ n² + 6n − 4` fails.
- `CubeDismantling.s3_three_le_twenty`: a solution in `[3]³` of projection area `20 < 23`.
- `CubeDismantling.s3_four_counterexample`: a solution in `[4]³` of projection area exactly `34` (and `34 < 36`).
- `CubeDismantling.s3_five_counterexample`: a solution in `[5]³` of projection area exactly `46` (and `46 < 51`).
- `CubeDismantling.cuboid_conjecture_false`: `C(3,3,6)` has a solution.
- `CubeDismantling.cuboid_even_solutions`: so do `C(3,3,8)` and `C(3,3,10)`.
- `CubeDismantling.cuboid_two_three_conjecture_false`: `C(2,3,9)` has a solution.
- `CubeDismantling.cuboid_two_three_nine`: the explicit solution of `C(2,3,9)`.
- `CubeDismantling.cuboid_two_three_family`: `C(2,3,k)` has a solution for `k = 9, 12, 15, 18, 21`.

## The witnesses

Coordinates are 0-based `(x,y,z)`.

- `[3]³`, area 7+7+6 = 20: (0,0,2) (0,2,0) (0,2,2) (1,0,1) (1,1,0) (1,1,2) (2,0,0) (2,2,0) (2,2,2)
- `[4]³`, area 34: (0,0,1) (0,2,0) (0,2,3) (0,3,1) (1,0,0) (1,3,0) (1,3,2) (2,1,0) (2,1,2) (2,2,1) (2,2,3) (3,0,0) (3,0,3) (3,2,0) (3,3,1) (3,3,3)
- `[5]³`, area 46: (0,0,2) (0,1,0) (0,2,2) (0,2,4) (0,4,2) (1,1,1) (1,1,3) (1,3,3) (1,4,4) (2,0,0) (2,0,2) (2,0,4) (2,2,0) (2,2,2) (2,2,4) (2,4,0) (2,4,3) (3,1,1) (3,3,1) (3,3,3) (4,0,2) (4,2,0) (4,2,2) (4,2,4) (4,4,3)
- `C(3,3,6)`: (0,0,1) (0,0,5) (0,1,2) (0,1,4) (0,2,0) (0,2,3) (0,2,5) (1,0,0) (1,0,3) (1,2,2) (2,0,1) (2,1,0) (2,1,2) (2,1,4) (2,2,5)
- `C(3,3,8)`: (0,0,0) (0,0,2) (0,0,7) (0,1,1) (0,1,4) (0,1,6) (0,2,7) (1,0,4) (1,1,0) (1,1,5) (1,2,1) (1,2,3) (1,2,6) (2,0,3) (2,0,5) (2,1,2) (2,2,0) (2,2,5) (2,2,7)
- `C(2,3,9)`: (0,0,0) (0,0,2) (0,0,6) (0,0,8) (0,1,3) (0,1,5) (0,2,0) (0,2,2) (0,2,4) (0,2,6) (0,2,8) (1,0,1) (1,0,3) (1,0,5) (1,1,0) (1,1,8) (1,2,7)
- `C(3,3,10)`: (0,0,0) (0,0,4) (0,1,2) (0,1,6) (0,1,8) (0,2,5) (0,2,7) (0,2,9) (1,0,1) (1,0,3) (1,0,6) (1,0,8) (1,1,0) (1,1,9) (1,2,1) (1,2,3) (2,0,4) (2,0,7) (2,0,9) (2,1,2) (2,1,5) (2,2,0) (2,2,4)

The witnesses used in Lean come from four searches: exhaustive enumeration of `[3]³` (the
area-20 solution); randomized dismantling (`[4]³`, `[5]³`, `C(3,3,6)`, `C(3,3,8)`, `C(3,3,10)`);
exhaustive enumeration of independent sets with greedy build-up (`C(2,3,9)`, below); and the layer
automaton (`C(2,3,k)` for `k = 12, 15, 18, 21`, below). The other searches below only reproduce or
cross-check them. As a
consistency check of the definitions, an independent enumeration of `[3]³` finds exactly 116
solutions, 12 of them perfect, as in the paper's Table 1. Their projection areas are 20, 21, 23,
25 and 27, so `s₃(3) = 20`; that lower bound is computed, not formalized.

For `n = 6` and `n = 7` the best areas found by randomized search were 70 and 98, above the
conjectured bounds 68 and 87.

`C(2,3,9)` and the computed non-existence results below come from an exhaustive enumeration.
By the paper's Theorem `t:notcontain` (stated there to generalise to cuboids; enumerator: `search/indep128.cpp`), an independent
set `S` is a solution if and only if the greedy build-up from `S` ends at the full cuboid. So it
suffices to enumerate all independent sets of size `(ab+bc+ca)/3`, layer by layer, and run the
greedy build-up on each. This reproduces the known cases (4 solutions in `C(2,2,5)`, 32 in
`C(2,3,6)`, 608 in `C(3,3,4)`) and finds:

- `C(2,3,9)`: 48 solutions among 88,059,310 independent sets of size 17;
- `C(2,2,8)`, `C(2,2,11)`, `C(2,2,14)`: no solution (7,086, 460,520 and 30,510,690 independent
  sets of sizes 12, 16, 20), consistent with the `C(2,2,k)` clause.

These non-existence results are computed, not formalized.

## Complete answer for `C(2,2,k)`, `C(2,3,k)` and `C(3,3,k)` (computed, not formalized)

**Lemma.** A set `S` of cubes is reachable from the full cuboid by dismantling if and only if the
edges between removed cubes (`R`, the complement of `S`) can be oriented without directed cycles
so that every `v ∈ R` has exactly `3 − |N(v) ∩ S|` out-neighbours. (If `S` is moreover
independent, it then has the extremal size, since every edge is destroyed exactly once, at the
earlier removal of its endpoints.)

*Proof.* Given a dismantling, orient each edge between removed cubes from the one removed first.
At the removal of `v` its present neighbours are its neighbours in `S` together with its
neighbours removed later, and there are exactly 3. Conversely, removing `R` in any linear
extension of such an orientation makes every move legal, by the same count. ∎

For a cuboid with a fixed `a × b` cross-section, every condition of the lemma is local between
adjacent layers except acyclicity. Acyclicity can be tracked by the reachability relation among
the current layer's cells through the part already processed. This gives a finite automaton over
layers, and once the set of reachable states repeats, the answer is known for every `k`.
The program `search/layers.cpp` (build: `g++ -O3 -std=c++20 -o layers layers.cpp`; run: `./layers 2 2` and `./layers 2 3`) finds:

- **`C(2,2,k)` has a solution if and only if `k ∈ {2, 5}`**; no valid prefix of 7 layers exists.
  So the `C(2,2,k)` clause of the conjecture holds for every `k ≥ 3`.
- **`C(2,3,k)` has a solution if and only if `k ≡ 0 (mod 3)` and `k ≥ 6`**; the reachable state
  sets after 12 layers equal those after 6, and the state graph contains pumpable cycles of
  length 6.
- **`C(3,3,k)` has a solution if and only if `k ≠ 2`** (`search/layers9.cpp`, which handles
  `a·b ≤ 9` with 128-bit state keys and uses that each finished cell's vertical edge is forced by
  its count; it reproduces the two answers above). The reachable state sets are equal after 11 and
  12 layers, and every `k ≤ 11` except 2 is accepted. So the `C(3,3,k)` clause fails exactly at
  the even `k ≥ 6`.

Together, the three clauses of the conjecture are settled: the first is true for `k ≥ 3`, the
second and third fail for infinitely many `k`.

Cross-checks: the automaton agrees with every exhaustive enumeration above and with
`C(3,3,1)` (1 solution), `C(3,3,2)` (none), `C(3,3,3)` (116, the paper's count) and `C(3,3,4)` (608) (`C(2,2,2)`,
`C(2,2,5)`, `C(2,3,6)`, `C(2,3,9)` solvable; `C(2,2,8)`, `C(2,2,11)`, `C(2,2,14)` not), and its
witnesses for `k = 12, 15, 18, 21` were replayed by independent code and are formalized here. Only `k ≡ 2 (mod 3)` is possible for
`C(2,2,k)` and only `k ≡ 0 (mod 3)` for `C(2,3,k)`, by the size condition.

## The proof

`CubeDismantling/Witness.lean` defines `replay`, which performs a list of moves and fails if some
listed cube is absent or does not have exactly three neighbours. `replay_sound` shows that a
successful replay from the full cuboid gives a reachable position. Each witness comes with a
dismantling, the reverse of the paper's greedy build-up. `decide +kernel` checks the replay,
independence, size and projection area.

## Repository map

- `Challenge.lean`: the definitions and statements. This is the file to audit.
- `Solution.lean`: the same statements, proved.
- `CubeDismantling/Defs.lean`: the definitions again, for the proof to import.
- `CubeDismantling/Witness.lean`: the replay machinery and the witnesses.
- `comparator.json`: the declarations that `lake comparator` checks against `Challenge.lean`.
- `formalization.yaml`: provenance, authorship, automation and review information.

## Build and check

```
lake exe cache get
lake build
scripts/verify-comparator.sh
```

Toolchain: Lean `v4.35.0-rc2`, Mathlib `v4.35.0-rc2`.

## Palomar

This project is prepared for the [Palomar registry](https://palomar-registry.org/); submissions go
through https://submit.palomar-registry.org/.
