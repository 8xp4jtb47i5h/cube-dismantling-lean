module

public import Mathlib

@[expose] public section

/-!
# Two conjectures on cube dismantling (arXiv:2603.23913) are false

J. Barát and I. M. Wanless, *A cube dismantling problem related to bootstrap percolation*,
arXiv:2603.23913. In a dismantling of the cuboid `C(a,b,c)`, each move removes a unit cube with
exactly three face-neighbours; a *solution* is a reachable set of pairwise non-adjacent cubes of
the extremal size `(ab+bc+ca)/3`, and `s₃(n)` is the least total size of the three orthogonal
projections of a solution in `[n]^3`.

* §5: "`s₃(n) ≥ n² + 6n − 4` for all `n`" (posed by Barát, Korondi and Varga, 2011).
* §8: "There is a solution for `C(3,3,k)` if and only if `k` is odd or `k = 4`."

The definitions follow the paper for `d = 3`; see `CubeDismantling/Defs.lean` for the
correspondence.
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


/-- The conjecture `s₃(n) ≥ n² + 6n − 4` (Barát–Korondi–Varga, restated as a conjecture in
arXiv:2603.23913, §5) is false: there are solutions in `[3]^3` with total projection area
`20 < 23`. -/
theorem s3_conjecture_false :
    ¬ ∀ n : ℕ, ∀ B : Finset (Cell n n n), IsSolution n n n B → n ^ 2 + 6 * n - 4 ≤ area B := by
  sorry

/-- A solution in `[3]^3` of projection area `20`, so `s₃(3) ≤ 20`. -/
theorem s3_three_le_twenty : ∃ B : Finset (Cell 3 3 3), IsSolution 3 3 3 B ∧ area B = 20 := by
  sorry

/-- The conjectured bound also fails for `n = 4`: a solution in `[4]^3` of projection area
`34 < 4² + 6·4 − 4 = 36`. -/
theorem s3_four_counterexample :
    ∃ B : Finset (Cell 4 4 4), IsSolution 4 4 4 B ∧ area B = 34 ∧ 34 < 4 ^ 2 + 6 * 4 - 4 := by
  sorry

/-- The conjectured bound also fails for `n = 5`: a solution in `[5]^3` of projection area
`46 < 5² + 6·5 − 4 = 51`. -/
theorem s3_five_counterexample :
    ∃ B : Finset (Cell 5 5 5), IsSolution 5 5 5 B ∧ area B = 46 ∧ 46 < 5 ^ 2 + 6 * 5 - 4 := by
  sorry

/-- The third part of the cuboid conjecture of arXiv:2603.23913, §8 ("there is a solution for
`C(3,3,k)` if and only if `k` is odd or `k = 4`"), is false: `C(3,3,6)` has a solution. -/
theorem cuboid_conjecture_false :
    ¬ ∀ k : ℕ, ((∃ B : Finset (Cell 3 3 k), IsSolution 3 3 k B) ↔ (Odd k ∨ k = 4)) := by
  sorry

/-- The cuboids `C(3,3,6)`, `C(3,3,8)` and `C(3,3,10)` all have solutions. -/
theorem cuboid_even_solutions :
    (∃ B : Finset (Cell 3 3 6), IsSolution 3 3 6 B) ∧
    (∃ B : Finset (Cell 3 3 8), IsSolution 3 3 8 B) ∧
    (∃ B : Finset (Cell 3 3 10), IsSolution 3 3 10 B) := by
  sorry

/-- The second part of the cuboid conjecture of arXiv:2603.23913, §8 ("there is a solution for
`C(2,3,k)` if and only if `k = 6`"), is false: `C(2,3,9)` has a solution. -/
theorem cuboid_two_three_conjecture_false :
    ¬ ∀ k : ℕ, ((∃ B : Finset (Cell 2 3 k), IsSolution 2 3 k B) ↔ k = 6) := by
  sorry

/-- The cuboid `C(2,3,9)` has a solution. -/
theorem cuboid_two_three_nine : ∃ B : Finset (Cell 2 3 9), IsSolution 2 3 9 B := by
  sorry

/-- `C(2,3,k)` has a solution for `k = 9, 12, 15, 18, 21`: the `C(2,3,k)` clause of the cuboid
conjecture fails for every one of these `k`. -/
theorem cuboid_two_three_family :
    (∃ B : Finset (Cell 2 3 9), IsSolution 2 3 9 B) ∧
    (∃ B : Finset (Cell 2 3 12), IsSolution 2 3 12 B) ∧
    (∃ B : Finset (Cell 2 3 15), IsSolution 2 3 15 B) ∧
    (∃ B : Finset (Cell 2 3 18), IsSolution 2 3 18 B) ∧
    (∃ B : Finset (Cell 2 3 21), IsSolution 2 3 21 B) := by
  sorry

end CubeDismantling
