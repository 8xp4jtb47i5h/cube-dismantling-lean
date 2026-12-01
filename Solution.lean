module

public import CubeDismantling

@[expose] public section

/-! # Proved solution

The statements of `Challenge.lean`, proved from the explicit witnesses in
`CubeDismantling/Witness.lean`. -/

namespace CubeDismantling

/-- The conjecture `s₃(n) ≥ n² + 6n − 4` (Barát–Korondi–Varga, restated as a conjecture in
arXiv:2603.23913, §5) is false: there are solutions in `[3]^3` with total projection area
`20 < 23`. -/
theorem s3_conjecture_false :
    ¬ ∀ n : ℕ, ∀ B : Finset (Cell n n n), IsSolution n n n B → n ^ 2 + 6 * n - 4 ≤ area B := by
  intro h
  have := h 3 s3_3Base s3_3_solution
  rw [s3_3_area] at this
  norm_num at this

/-- A solution in `[3]^3` of projection area `20`, so `s₃(3) ≤ 20`. -/
theorem s3_three_le_twenty : ∃ B : Finset (Cell 3 3 3), IsSolution 3 3 3 B ∧ area B = 20 :=
  ⟨s3_3Base, s3_3_solution, s3_3_area⟩

/-- The conjectured bound also fails for `n = 4`: a solution in `[4]^3` of projection area
`34 < 4² + 6·4 − 4 = 36`. -/
theorem s3_four_counterexample :
    ∃ B : Finset (Cell 4 4 4), IsSolution 4 4 4 B ∧ area B = 34 ∧ 34 < 4 ^ 2 + 6 * 4 - 4 :=
  ⟨s3_4Base, s3_4_solution, s3_4_area, by norm_num⟩

/-- The conjectured bound also fails for `n = 5`: a solution in `[5]^3` of projection area
`46 < 5² + 6·5 − 4 = 51`. -/
theorem s3_five_counterexample :
    ∃ B : Finset (Cell 5 5 5), IsSolution 5 5 5 B ∧ area B = 46 ∧ 46 < 5 ^ 2 + 6 * 5 - 4 :=
  ⟨s3_5Base, s3_5_solution, s3_5_area, by norm_num⟩

/-- The third part of the cuboid conjecture of arXiv:2603.23913, §8 ("there is a solution for
`C(3,3,k)` if and only if `k` is odd or `k = 4`"), is false: `C(3,3,6)` has a solution. -/
theorem cuboid_conjecture_false :
    ¬ ∀ k : ℕ, ((∃ B : Finset (Cell 3 3 k), IsSolution 3 3 k B) ↔ (Odd k ∨ k = 4)) := by
  intro h
  have h6 := (h 6).1 ⟨c336Base, c336_solution⟩
  rcases h6 with h6 | h6
  · exact absurd h6 (by decide)
  · exact absurd h6 (by decide)

/-- The cuboids `C(3,3,6)`, `C(3,3,8)` and `C(3,3,10)` all have solutions. -/
theorem cuboid_even_solutions :
    (∃ B : Finset (Cell 3 3 6), IsSolution 3 3 6 B) ∧
    (∃ B : Finset (Cell 3 3 8), IsSolution 3 3 8 B) ∧
    (∃ B : Finset (Cell 3 3 10), IsSolution 3 3 10 B) :=
  ⟨⟨_, c336_solution⟩, ⟨_, c338_solution⟩, ⟨_, c3310_solution⟩⟩

/-- The second part of the cuboid conjecture of arXiv:2603.23913, §8 ("there is a solution for
`C(2,3,k)` if and only if `k = 6`"), is false: `C(2,3,9)` has a solution. -/
theorem cuboid_two_three_conjecture_false :
    ¬ ∀ k : ℕ, ((∃ B : Finset (Cell 2 3 k), IsSolution 2 3 k B) ↔ k = 6) := by
  intro h
  exact absurd ((h 9).1 ⟨c239Base, c239_solution⟩) (by decide)

/-- The cuboid `C(2,3,9)` has a solution. -/
theorem cuboid_two_three_nine : ∃ B : Finset (Cell 2 3 9), IsSolution 2 3 9 B :=
  ⟨_, c239_solution⟩

/-- `C(2,3,k)` has a solution for `k = 9, 12, 15, 18, 21`: the `C(2,3,k)` clause of the cuboid
conjecture fails for every one of these `k`. -/
theorem cuboid_two_three_family :
    (∃ B : Finset (Cell 2 3 9), IsSolution 2 3 9 B) ∧
    (∃ B : Finset (Cell 2 3 12), IsSolution 2 3 12 B) ∧
    (∃ B : Finset (Cell 2 3 15), IsSolution 2 3 15 B) ∧
    (∃ B : Finset (Cell 2 3 18), IsSolution 2 3 18 B) ∧
    (∃ B : Finset (Cell 2 3 21), IsSolution 2 3 21 B) :=
  ⟨⟨_, c239_solution⟩, ⟨_, c23_12_solution⟩, ⟨_, c23_15_solution⟩, ⟨_, c23_18_solution⟩,
    ⟨_, c23_21_solution⟩⟩

end CubeDismantling
