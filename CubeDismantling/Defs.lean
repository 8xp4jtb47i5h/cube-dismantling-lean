module

public import Mathlib

@[expose] public section

/-!
# Cube dismantling (Barát–Wanless): definitions

Definitions from J. Barát and I. M. Wanless, *A cube dismantling problem related to bootstrap percolation*,
arXiv:2603.23913, specialised to dimension `d = 3` and to the cuboid `C(a,b,c)` of `a·b·c` unit
cubes (the cube `[n]^3` is `C(n,n,n)`).

* Two unit cubes are *neighbours* if they share a 2-dimensional face, i.e. their coordinates
  differ by one in exactly one coordinate.
* A *position* is a set of unit cubes. A *move* removes a cube that has precisely `d = 3`
  neighbours in the current position.
* A position is *reachable* if it is obtained from the full cuboid by a sequence of moves.
* A *solution* is a reachable set of pairwise non-adjacent cubes of the extremal size
  `(ab + bc + ca)/3` (for the cube `[n]^3` this is `n^2`), stated without division as
  `3 · |B| = ab + bc + ca`.
* The *area* of a position is the total size of its three orthogonal projections.
-/

namespace CubeDismantling

/-- The unit cubes of the cuboid `C(a,b,c)`, indexed by their three coordinates. -/
abbrev Cell (a b c : ℕ) := Fin a × Fin b × Fin c

/-- Two coordinates differ by exactly one. -/
def Near (x y : ℕ) : Prop := x + 1 = y ∨ y + 1 = x

/-- Two unit cubes are neighbours if they share a face. -/
def Adj {a b c : ℕ} (p q : Cell a b c) : Prop :=
  (Near p.1 q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 = q.2.2) ∨
  (p.1 = q.1 ∧ Near p.2.1 q.2.1 ∧ p.2.2 = q.2.2) ∨
  (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ Near p.2.2 q.2.2)

instance {x y : ℕ} : Decidable (Near x y) := inferInstanceAs (Decidable (_ ∨ _))

instance {a b c : ℕ} (p q : Cell a b c) : Decidable (Adj p q) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- The number of neighbours of `v` in the position `P`. -/
def degree {a b c : ℕ} (P : Finset (Cell a b c)) (v : Cell a b c) : ℕ :=
  (P.filter (fun u => Adj v u)).card

/-- One move of the dismantling process: remove a cube with exactly three neighbours. -/
def Move {a b c : ℕ} (P Q : Finset (Cell a b c)) : Prop :=
  ∃ v ∈ P, degree P v = 3 ∧ Q = P.erase v

/-- A position reachable from the full cuboid by moves. -/
def Reachable {a b c : ℕ} (P : Finset (Cell a b c)) : Prop :=
  Relation.ReflTransGen Move Finset.univ P

/-- No two cubes of `P` are neighbours. -/
def Independent {a b c : ℕ} (P : Finset (Cell a b c)) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, ¬ Adj p q

/-- A solution of the cuboid `C(a,b,c)`: a reachable independent position of size
`(ab + bc + ca)/3`. -/
def IsSolution (a b c : ℕ) (B : Finset (Cell a b c)) : Prop :=
  Reachable B ∧ Independent B ∧ 3 * B.card = a * b + b * c + c * a

/-- The total size of the three orthogonal projections of a position. -/
def area {a b c : ℕ} (B : Finset (Cell a b c)) : ℕ :=
  (B.image fun p => (p.2.1, p.2.2)).card + (B.image fun p => (p.1, p.2.2)).card +
    (B.image fun p => (p.1, p.2.1)).card

end CubeDismantling
