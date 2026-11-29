# Two cube dismantling conjectures are false, in Lean 4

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

This repository proves that the first conjecture and the `C(3,3,k)` clause of the second are false:

- `CubeDismantling.s3_conjecture_false`: the bound `s₃(n) ≥ n² + 6n − 4` fails.
- `CubeDismantling.s3_three_le_twenty`: a solution in `[3]³` of projection area `20 < 23`.
- `CubeDismantling.s3_four_counterexample`: a solution in `[4]³` of projection area exactly `34` (and `34 < 36`).
- `CubeDismantling.s3_five_counterexample`: a solution in `[5]³` of projection area exactly `46` (and `46 < 51`).
- `CubeDismantling.cuboid_conjecture_false`: `C(3,3,6)` has a solution.
- `CubeDismantling.cuboid_even_solutions`: so do `C(3,3,8)` and `C(3,3,10)`.

## The witnesses

Coordinates are 0-based `(x,y,z)`.

- `[3]³`, area 7+7+6 = 20: (0,0,2) (0,2,0) (0,2,2) (1,0,1) (1,1,0) (1,1,2) (2,0,0) (2,2,0) (2,2,2)
- `[4]³`, area 34: (0,0,1) (0,2,0) (0,2,3) (0,3,1) (1,0,0) (1,3,0) (1,3,2) (2,1,0) (2,1,2) (2,2,1) (2,2,3) (3,0,0) (3,0,3) (3,2,0) (3,3,1) (3,3,3)
- `[5]³`, area 46: (0,0,2) (0,1,0) (0,2,2) (0,2,4) (0,4,2) (1,1,1) (1,1,3) (1,3,3) (1,4,4) (2,0,0) (2,0,2) (2,0,4) (2,2,0) (2,2,2) (2,2,4) (2,4,0) (2,4,3) (3,1,1) (3,3,1) (3,3,3) (4,0,2) (4,2,0) (4,2,2) (4,2,4) (4,4,3)
- `C(3,3,6)`: (0,0,1) (0,0,5) (0,1,2) (0,1,4) (0,2,0) (0,2,3) (0,2,5) (1,0,0) (1,0,3) (1,2,2) (2,0,1) (2,1,0) (2,1,2) (2,1,4) (2,2,5)
- `C(3,3,8)`: (0,0,0) (0,0,2) (0,0,7) (0,1,1) (0,1,4) (0,1,6) (0,2,7) (1,0,4) (1,1,0) (1,1,5) (1,2,1) (1,2,3) (1,2,6) (2,0,3) (2,0,5) (2,1,2) (2,2,0) (2,2,5) (2,2,7)
- `C(3,3,10)`: (0,0,0) (0,0,4) (0,1,2) (0,1,6) (0,1,8) (0,2,5) (0,2,7) (0,2,9) (1,0,1) (1,0,3) (1,0,6) (1,0,8) (1,1,0) (1,1,9) (1,2,1) (1,2,3) (2,0,4) (2,0,7) (2,0,9) (2,1,2) (2,1,5) (2,2,0) (2,2,4)

The witnesses were found by exhaustive enumeration (`[3]³`) and by randomized dismantling. As a
consistency check of the definitions, an independent enumeration of `[3]³` finds exactly 116
solutions, 12 of them perfect, as in the paper's Table 1. Their projection areas are 20, 21, 23,
25 and 27, so `s₃(3) = 20`; that lower bound is computed, not formalized.

For `n = 6` and `n = 7` the best areas found by randomized search were 70 and 98, above the
conjectured bounds 68 and 87.

Randomized searches found no solutions for the open boxes `C(2,2,k)` with `6 ≤ k ≤ 12`,
`C(2,3,k)` with `k ∈ {7,8,9,10,12}` or `C(3,3,k)` with `k ∈ {11,12,13,14,16}`. This is not
evidence of non-existence for the larger boxes: even `C(3,3,10)` needed many runs.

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
