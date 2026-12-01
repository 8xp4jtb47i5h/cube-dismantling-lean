module

public import CubeDismantling.Defs

@[expose] public section

/-!
# Replaying a dismantling, and the explicit witnesses

`replay P moves` performs the listed moves from `P`, failing if some listed cube is absent or
does not have exactly three neighbours. A successful replay from the full cuboid proves
reachability (`reachable_of_replay`). The witnesses below were found by computer search; each
dismantling is the reverse of the paper's greedy build-up from the base position.
-/

namespace CubeDismantling

variable {a b c : ℕ}

/-- Perform one move, if it is legal. -/
def step (P : Finset (Cell a b c)) (v : Cell a b c) : Option (Finset (Cell a b c)) :=
  if v ∈ P ∧ degree P v = 3 then some (P.erase v) else none

/-- Perform a list of moves. -/
def replay : Finset (Cell a b c) → List (Cell a b c) → Option (Finset (Cell a b c))
  | P, [] => some P
  | P, v :: vs => match step P v with
    | some Q => replay Q vs
    | none => none

theorem move_of_step {P Q : Finset (Cell a b c)} {v : Cell a b c} (h : step P v = some Q) :
    Move P Q := by
  unfold step at h
  split_ifs at h with hv
  · exact ⟨v, hv.1, hv.2, (Option.some.inj h).symm⟩

theorem replay_sound : ∀ (l : List (Cell a b c)) (P Q : Finset (Cell a b c)),
    replay P l = some Q → Relation.ReflTransGen Move P Q
  | [], P, Q, h => by
    simp only [replay, Option.some.injEq] at h
    exact h ▸ Relation.ReflTransGen.refl
  | v :: vs, P, Q, h => by
    simp only [replay] at h
    split at h
    · rename_i R hR
      exact Relation.ReflTransGen.head (move_of_step hR) (replay_sound vs R Q h)
    · exact absurd h (by simp)

theorem reachable_of_replay {B : Finset (Cell a b c)} (l : List (Cell a b c))
    (h : replay Finset.univ l = some B) : Reachable B :=
  replay_sound l _ _ h


/-- Base position `s3_3` in `C(3,3,3)`. -/
def s3_3Base : Finset (Cell 3 3 3) :=
  ([(0, 0, 2), (0, 2, 0), (0, 2, 2), (1, 0, 1), (1, 1, 0), (1, 1, 2), (2, 0, 0), (2, 2, 0),
    (2, 2, 2)] : List (Cell 3 3 3)).toFinset

/-- A dismantling of `C(3,3,3)` down to `s3_3Base`. -/
def s3_3Moves : List (Cell 3 3 3) :=
  [(0, 0, 0), (0, 1, 0), (0, 0, 1), (2, 0, 2), (2, 0, 1), (0, 1, 1), (2, 1, 2), (2, 1, 1),
    (0, 2, 1), (2, 2, 1), (1, 2, 1), (2, 1, 0), (1, 2, 2), (1, 2, 0), (1, 1, 1), (1, 0, 2),
    (1, 0, 0), (0, 1, 2)]

theorem s3_3_replay : replay Finset.univ s3_3Moves = some s3_3Base := by
  decide +kernel

theorem s3_3_independent : Independent s3_3Base := by
  unfold Independent; decide +kernel

theorem s3_3_card : 3 * s3_3Base.card = 3 * 3 + 3 * 3 + 3 * 3 := by
  decide +kernel

theorem s3_3_area : area s3_3Base = 20 := by
  decide +kernel

theorem s3_3_solution : IsSolution 3 3 3 s3_3Base :=
  ⟨reachable_of_replay _ s3_3_replay, s3_3_independent, s3_3_card⟩


/-- Base position `s3_4` in `C(4,4,4)`. -/
def s3_4Base : Finset (Cell 4 4 4) :=
  ([(0, 0, 1), (0, 2, 0), (0, 2, 3), (0, 3, 1), (1, 0, 0), (1, 3, 0), (1, 3, 2), (2, 1, 0),
    (2, 1, 2), (2, 2, 1), (2, 2, 3), (3, 0, 0), (3, 0, 3), (3, 2, 0), (3, 3, 1), (3, 3, 3)] : List (Cell 4 4 4)).toFinset

/-- A dismantling of `C(4,4,4)` down to `s3_4Base`. -/
def s3_4Moves : List (Cell 4 4 4) :=
  [(0, 0, 3), (0, 0, 2), (1, 0, 3), (1, 0, 2), (0, 1, 3), (0, 0, 0), (2, 0, 3), (2, 0, 2),
    (1, 1, 3), (0, 1, 0), (3, 0, 2), (3, 0, 1), (2, 1, 3), (2, 0, 1), (1, 0, 1), (0, 1, 2),
    (0, 1, 1), (3, 1, 3), (3, 1, 2), (1, 1, 2), (1, 1, 1), (1, 1, 0), (0, 3, 3), (0, 3, 2),
    (0, 2, 2), (0, 2, 1), (3, 3, 0), (3, 2, 3), (3, 2, 2), (3, 1, 1), (2, 3, 0), (1, 3, 3),
    (1, 2, 3), (1, 2, 2), (1, 2, 1), (1, 2, 0), (3, 3, 2), (3, 2, 1), (3, 1, 0), (2, 3, 3),
    (2, 3, 2), (2, 3, 1), (2, 2, 2), (2, 2, 0), (2, 1, 1), (2, 0, 0), (1, 3, 1), (0, 3, 0)]

theorem s3_4_replay : replay Finset.univ s3_4Moves = some s3_4Base := by
  decide +kernel

theorem s3_4_independent : Independent s3_4Base := by
  unfold Independent; decide +kernel

theorem s3_4_card : 3 * s3_4Base.card = 4 * 4 + 4 * 4 + 4 * 4 := by
  decide +kernel

theorem s3_4_area : area s3_4Base = 34 := by
  decide +kernel

theorem s3_4_solution : IsSolution 4 4 4 s3_4Base :=
  ⟨reachable_of_replay _ s3_4_replay, s3_4_independent, s3_4_card⟩


/-- Base position `c336` in `C(3,3,6)`. -/
def c336Base : Finset (Cell 3 3 6) :=
  ([(0, 0, 1), (0, 0, 5), (0, 1, 2), (0, 1, 4), (0, 2, 0), (0, 2, 3), (0, 2, 5), (1, 0, 0),
    (1, 0, 3), (1, 2, 2), (2, 0, 1), (2, 1, 0), (2, 1, 2), (2, 1, 4), (2, 2, 5)] : List (Cell 3 3 6)).toFinset

/-- A dismantling of `C(3,3,6)` down to `c336Base`. -/
def c336Moves : List (Cell 3 3 6) :=
  [(2, 2, 0), (0, 0, 0), (2, 2, 1), (1, 2, 0), (0, 1, 0), (2, 2, 2), (2, 0, 5), (2, 0, 4),
    (1, 2, 1), (1, 1, 0), (1, 0, 5), (1, 0, 4), (0, 2, 1), (0, 1, 1), (0, 0, 4), (0, 0, 3),
    (0, 0, 2), (2, 2, 3), (2, 1, 5), (2, 0, 3), (2, 0, 2), (1, 1, 5), (1, 1, 1), (1, 0, 2),
    (2, 2, 4), (2, 1, 3), (2, 1, 1), (2, 0, 0), (1, 2, 5), (1, 2, 4), (1, 2, 3), (1, 1, 4),
    (1, 1, 3), (1, 1, 2), (1, 0, 1), (0, 2, 4), (0, 2, 2), (0, 1, 5), (0, 1, 3)]

theorem c336_replay : replay Finset.univ c336Moves = some c336Base := by
  decide +kernel

theorem c336_independent : Independent c336Base := by
  unfold Independent; decide +kernel

theorem c336_card : 3 * c336Base.card = 3 * 3 + 3 * 6 + 6 * 3 := by
  decide +kernel

theorem c336_area : area c336Base = 33 := by
  decide +kernel

theorem c336_solution : IsSolution 3 3 6 c336Base :=
  ⟨reachable_of_replay _ c336_replay, c336_independent, c336_card⟩


/-- Base position `c338` in `C(3,3,8)`. -/
def c338Base : Finset (Cell 3 3 8) :=
  ([(0, 0, 0), (0, 0, 2), (0, 0, 7), (0, 1, 1), (0, 1, 4), (0, 1, 6), (0, 2, 7), (1, 0, 4),
    (1, 1, 0), (1, 1, 5), (1, 2, 1), (1, 2, 3), (1, 2, 6), (2, 0, 3), (2, 0, 5), (2, 1, 2),
    (2, 2, 0), (2, 2, 5), (2, 2, 7)] : List (Cell 3 3 8)).toFinset

/-- A dismantling of `C(3,3,8)` down to `c338Base`. -/
def c338Moves : List (Cell 3 3 8) :=
  [(2, 0, 0), (0, 2, 0), (2, 1, 0), (2, 0, 1), (1, 0, 0), (0, 2, 1), (2, 1, 1), (2, 0, 7),
    (2, 0, 6), (1, 0, 7), (1, 0, 6), (1, 0, 1), (0, 2, 2), (0, 0, 6), (0, 0, 5), (0, 0, 4),
    (0, 0, 3), (2, 2, 1), (2, 0, 2), (1, 0, 2), (0, 2, 3), (0, 1, 3), (0, 1, 2), (2, 2, 2),
    (1, 2, 2), (1, 1, 2), (1, 0, 3), (1, 1, 3), (2, 2, 3), (2, 1, 3), (0, 2, 4), (2, 2, 4),
    (2, 1, 7), (2, 1, 6), (2, 1, 4), (1, 2, 4), (1, 1, 7), (0, 2, 5), (2, 2, 6), (2, 1, 5),
    (2, 0, 4), (1, 2, 7), (1, 2, 5), (1, 2, 0), (1, 1, 6), (1, 1, 4), (1, 1, 1), (1, 0, 5),
    (0, 2, 6), (0, 1, 7), (0, 1, 5), (0, 1, 0), (0, 0, 1)]

theorem c338_replay : replay Finset.univ c338Moves = some c338Base := by
  decide +kernel

theorem c338_independent : Independent c338Base := by
  unfold Independent; decide +kernel

theorem c338_card : 3 * c338Base.card = 3 * 3 + 3 * 8 + 8 * 3 := by
  decide +kernel

theorem c338_area : area c338Base = 44 := by
  decide +kernel

theorem c338_solution : IsSolution 3 3 8 c338Base :=
  ⟨reachable_of_replay _ c338_replay, c338_independent, c338_card⟩


/-- Base position `c3310` in `C(3,3,10)`. -/
def c3310Base : Finset (Cell 3 3 10) :=
  ([(0, 0, 0), (0, 0, 4), (0, 1, 2), (0, 1, 6), (0, 1, 8), (0, 2, 5), (0, 2, 7), (0, 2, 9),
    (1, 0, 1), (1, 0, 3), (1, 0, 6), (1, 0, 8), (1, 1, 0), (1, 1, 9), (1, 2, 1), (1, 2, 3),
    (2, 0, 4), (2, 0, 7), (2, 0, 9), (2, 1, 2), (2, 1, 5), (2, 2, 0), (2, 2, 4)] : List (Cell 3 3 10)).toFinset

/-- A dismantling of `C(3,3,10)` down to `c3310Base`. -/
def c3310Moves : List (Cell 3 3 10) :=
  [(0, 2, 0), (0, 1, 0), (0, 2, 1), (0, 1, 1), (0, 0, 1), (0, 0, 2), (0, 2, 2), (0, 0, 3),
    (2, 0, 0), (0, 2, 3), (0, 1, 3), (2, 1, 0), (2, 0, 1), (0, 2, 4), (0, 1, 4), (0, 0, 9),
    (0, 0, 8), (0, 0, 7), (0, 0, 6), (0, 0, 5), (2, 2, 9), (2, 2, 8), (2, 2, 7), (2, 2, 6),
    (2, 1, 9), (2, 1, 8), (2, 1, 7), (2, 1, 6), (2, 1, 1), (2, 0, 6), (2, 0, 5), (1, 0, 5),
    (0, 1, 5), (2, 2, 5), (2, 2, 1), (2, 0, 2), (1, 2, 9), (1, 2, 8), (1, 2, 7), (1, 2, 6),
    (1, 2, 5), (1, 1, 5), (2, 2, 2), (2, 0, 3), (1, 1, 6), (2, 2, 3), (2, 1, 3), (1, 2, 4),
    (1, 1, 7), (1, 1, 4), (1, 0, 2), (2, 1, 4), (2, 0, 8), (1, 2, 2), (1, 2, 0), (1, 1, 8),
    (1, 1, 3), (1, 1, 2), (1, 1, 1), (1, 0, 9), (1, 0, 7), (1, 0, 4), (1, 0, 0), (0, 2, 8),
    (0, 2, 6), (0, 1, 9), (0, 1, 7)]

theorem c3310_replay : replay Finset.univ c3310Moves = some c3310Base := by
  decide +kernel

theorem c3310_independent : Independent c3310Base := by
  unfold Independent; decide +kernel

theorem c3310_card : 3 * c3310Base.card = 3 * 3 + 3 * 10 + 10 * 3 := by
  decide +kernel

theorem c3310_area : area c3310Base = 50 := by
  decide +kernel

theorem c3310_solution : IsSolution 3 3 10 c3310Base :=
  ⟨reachable_of_replay _ c3310_replay, c3310_independent, c3310_card⟩


/-- Base position `s3_5` in `C(5,5,5)`. -/
def s3_5Base : Finset (Cell 5 5 5) :=
  ([(0, 0, 2), (0, 1, 0), (0, 2, 2), (0, 2, 4), (0, 4, 2), (1, 1, 1), (1, 1, 3), (1, 3, 3),
    (1, 4, 4), (2, 0, 0), (2, 0, 2), (2, 0, 4), (2, 2, 0), (2, 2, 2), (2, 2, 4), (2, 4, 0),
    (2, 4, 3), (3, 1, 1), (3, 3, 1), (3, 3, 3), (4, 0, 2), (4, 2, 0), (4, 2, 2), (4, 2, 4),
    (4, 4, 3)] : List (Cell 5 5 5)).toFinset

/-- A dismantling of `C(5,5,5)` down to `s3_5Base`. -/
def s3_5Moves : List (Cell 5 5 5) :=
  [(0, 4, 0), (1, 4, 0), (0, 4, 1), (0, 3, 0), (4, 4, 0), (4, 0, 0), (3, 4, 0), (3, 0, 0),
    (1, 4, 1), (1, 3, 0), (0, 3, 1), (0, 0, 0), (4, 4, 1), (4, 3, 0), (4, 1, 0), (4, 0, 1),
    (3, 4, 1), (3, 3, 0), (3, 0, 1), (2, 4, 1), (2, 3, 0), (1, 3, 1), (1, 0, 0), (0, 4, 4),
    (0, 4, 3), (0, 3, 4), (0, 3, 3), (0, 3, 2), (0, 2, 0), (0, 0, 1), (4, 4, 2), (4, 3, 1),
    (4, 1, 1), (4, 0, 4), (4, 0, 3), (3, 4, 2), (3, 1, 0), (3, 0, 4), (3, 0, 3), (3, 0, 2),
    (2, 4, 2), (2, 3, 1), (1, 4, 2), (1, 3, 2), (1, 2, 0), (1, 1, 0), (1, 0, 1), (0, 2, 1),
    (0, 0, 4), (0, 0, 3), (4, 3, 2), (4, 1, 4), (4, 1, 3), (4, 1, 2), (3, 2, 0), (3, 1, 4),
    (3, 1, 3), (3, 1, 2), (2, 3, 2), (2, 1, 0), (2, 0, 1), (1, 2, 1), (1, 0, 4), (1, 0, 3),
    (0, 1, 4), (0, 1, 1), (4, 4, 4), (4, 3, 4), (4, 3, 3), (4, 2, 3), (4, 2, 1), (3, 4, 4),
    (3, 3, 4), (3, 3, 2), (3, 2, 4), (3, 2, 3), (3, 2, 2), (3, 2, 1), (2, 2, 1), (2, 1, 1),
    (2, 0, 3), (1, 1, 4), (1, 0, 2), (0, 1, 3), (0, 1, 2), (2, 1, 4), (2, 1, 3), (2, 1, 2),
    (1, 1, 2), (1, 2, 2), (0, 2, 3), (2, 4, 4), (2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3),
    (2, 2, 3), (3, 4, 3), (2, 3, 3), (1, 4, 3)]

theorem s3_5_replay : replay Finset.univ s3_5Moves = some s3_5Base := by
  decide +kernel

theorem s3_5_independent : Independent s3_5Base := by
  unfold Independent; decide +kernel

theorem s3_5_card : 3 * s3_5Base.card = 5 * 5 + 5 * 5 + 5 * 5 := by
  decide +kernel

theorem s3_5_area : area s3_5Base = 46 := by
  decide +kernel

theorem s3_5_solution : IsSolution 5 5 5 s3_5Base :=
  ⟨reachable_of_replay _ s3_5_replay, s3_5_independent, s3_5_card⟩


/-- Base position `c239` in `C(2,3,9)`. -/
def c239Base : Finset (Cell 2 3 9) :=
  ([(0, 0, 0), (0, 0, 2), (0, 0, 6), (0, 0, 8), (0, 1, 3), (0, 1, 5), (0, 2, 0), (0, 2, 2),
    (0, 2, 4), (0, 2, 6), (0, 2, 8), (1, 0, 1), (1, 0, 3), (1, 0, 5), (1, 1, 0), (1, 1, 8),
    (1, 2, 7)] : List (Cell 2 3 9)).toFinset

/-- A dismantling of `C(2,3,9)` down to `c239Base`. -/
def c239Moves : List (Cell 2 3 9) :=
  [(1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 2, 4), (1, 2, 5), (1, 0, 8), (1, 0, 7),
    (1, 0, 6), (1, 2, 6), (1, 1, 6), (0, 0, 7), (1, 1, 7), (1, 1, 5), (1, 1, 4), (1, 1, 3),
    (1, 1, 2), (1, 1, 1), (1, 0, 4), (0, 2, 1), (0, 1, 7), (0, 1, 1), (0, 0, 4), (1, 2, 8),
    (1, 0, 2), (1, 0, 0), (0, 2, 7), (0, 2, 5), (0, 2, 3), (0, 1, 8), (0, 1, 6), (0, 1, 4),
    (0, 1, 2), (0, 1, 0), (0, 0, 5), (0, 0, 3), (0, 0, 1)]

theorem c239_replay : replay Finset.univ c239Moves = some c239Base := by
  decide +kernel

theorem c239_independent : Independent c239Base := by
  unfold Independent; decide +kernel

theorem c239_card : 3 * c239Base.card = 2 * 3 + 3 * 9 + 9 * 2 := by
  decide +kernel

theorem c239_area : area c239Base = 36 := by
  decide +kernel

theorem c239_solution : IsSolution 2 3 9 c239Base :=
  ⟨reachable_of_replay _ c239_replay, c239_independent, c239_card⟩


/-- Base position `c23_12` in `C(2,3,12)`. -/
def c23_12Base : Finset (Cell 2 3 12) :=
  ([(0, 0, 1), (0, 0, 9), (0, 1, 0), (0, 1, 3), (0, 1, 8), (0, 1, 11), (0, 2, 2), (0, 2, 4),
    (0, 2, 6), (0, 2, 10), (1, 0, 0), (1, 0, 3), (1, 0, 5), (1, 0, 7), (1, 0, 11), (1, 1, 2),
    (1, 1, 6), (1, 1, 9), (1, 2, 0), (1, 2, 5), (1, 2, 8), (1, 2, 11)] : List (Cell 2 3 12)).toFinset

/-- A dismantling of `C(2,3,12)` down to `c23_12Base`. -/
def c23_12Moves : List (Cell 2 3 12) :=
  [(0, 2, 0), (0, 2, 1), (1, 2, 1), (0, 0, 11), (0, 0, 10), (1, 2, 2), (1, 0, 10), (1, 0, 9),
    (1, 0, 8), (0, 0, 8), (0, 0, 7), (0, 0, 6), (0, 0, 5), (0, 0, 4), (1, 2, 3), (1, 0, 4),
    (1, 2, 4), (1, 1, 4), (0, 1, 4), (0, 1, 5), (0, 1, 6), (0, 1, 7), (0, 2, 7), (0, 2, 8),
    (0, 2, 9), (0, 0, 3), (0, 0, 2), (1, 2, 9), (1, 0, 2), (1, 0, 1), (1, 2, 10), (1, 2, 7),
    (1, 1, 10), (1, 1, 7), (1, 1, 1), (0, 1, 1), (1, 2, 6), (1, 1, 11), (1, 1, 8), (1, 1, 5),
    (1, 1, 3), (1, 1, 0), (1, 0, 6), (0, 2, 11), (0, 2, 5), (0, 2, 3), (0, 1, 10), (0, 1, 9),
    (0, 1, 2), (0, 0, 0)]

theorem c23_12_replay : replay Finset.univ c23_12Moves = some c23_12Base := by
  decide +kernel

theorem c23_12_independent : Independent c23_12Base := by
  unfold Independent; decide +kernel

theorem c23_12_card : 3 * c23_12Base.card = 2 * 3 + 3 * 12 + 12 * 2 := by
  decide +kernel

theorem c23_12_area : area c23_12Base = 47 := by
  decide +kernel

theorem c23_12_solution : IsSolution 2 3 12 c23_12Base :=
  ⟨reachable_of_replay _ c23_12_replay, c23_12_independent, c23_12_card⟩


/-- Base position `c23_15` in `C(2,3,15)`. -/
def c23_15Base : Finset (Cell 2 3 15) :=
  ([(0, 0, 0), (0, 0, 2), (0, 0, 11), (0, 0, 13), (0, 1, 3), (0, 1, 5), (0, 1, 9), (0, 1, 14),
    (0, 2, 0), (0, 2, 2), (0, 2, 4), (0, 2, 6), (0, 2, 8), (1, 0, 3), (1, 0, 5), (1, 0, 7),
    (1, 0, 9), (1, 0, 12), (1, 0, 14), (1, 1, 0), (1, 1, 6), (1, 1, 8), (1, 1, 11), (1, 2, 1),
    (1, 2, 10), (1, 2, 12), (1, 2, 14)] : List (Cell 2 3 15)).toFinset

/-- A dismantling of `C(2,3,15)` down to `c23_15Base`. -/
def c23_15Moves : List (Cell 2 3 15) :=
  [(1, 0, 0), (1, 0, 1), (1, 0, 2), (0, 2, 14), (0, 2, 13), (0, 2, 12), (0, 2, 11), (0, 2, 10),
    (0, 2, 9), (1, 2, 9), (1, 2, 8), (1, 2, 7), (1, 2, 6), (1, 2, 5), (1, 2, 4), (1, 2, 3),
    (1, 2, 2), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 0, 4), (0, 0, 4), (0, 0, 5), (0, 0, 6),
    (0, 0, 7), (0, 0, 8), (0, 0, 9), (0, 0, 10), (0, 1, 10), (0, 1, 11), (0, 1, 12), (0, 1, 13),
    (0, 0, 1), (1, 2, 13), (1, 1, 13), (1, 1, 1), (1, 0, 10), (0, 2, 7), (0, 1, 7), (0, 1, 1),
    (1, 2, 11), (1, 2, 0), (1, 1, 14), (1, 1, 12), (1, 1, 10), (1, 1, 9), (1, 1, 7), (1, 1, 5),
    (1, 0, 13), (1, 0, 11), (1, 0, 8), (1, 0, 6), (0, 2, 5), (0, 2, 3), (0, 2, 1), (0, 1, 8),
    (0, 1, 6), (0, 1, 4), (0, 1, 2), (0, 1, 0), (0, 0, 14), (0, 0, 12), (0, 0, 3)]

theorem c23_15_replay : replay Finset.univ c23_15Moves = some c23_15Base := by
  decide +kernel

theorem c23_15_independent : Independent c23_15Base := by
  unfold Independent; decide +kernel

theorem c23_15_card : 3 * c23_15Base.card = 2 * 3 + 3 * 15 + 15 * 2 := by
  decide +kernel

theorem c23_15_area : area c23_15Base = 56 := by
  decide +kernel

theorem c23_15_solution : IsSolution 2 3 15 c23_15Base :=
  ⟨reachable_of_replay _ c23_15_replay, c23_15_independent, c23_15_card⟩


/-- Base position `c23_18` in `C(2,3,18)`. -/
def c23_18Base : Finset (Cell 2 3 18) :=
  ([(0, 0, 4), (0, 0, 10), (0, 0, 15), (0, 0, 17), (0, 1, 0), (0, 1, 5), (0, 1, 7), (0, 1, 11),
    (0, 1, 14), (0, 2, 1), (0, 2, 3), (0, 2, 6), (0, 2, 9), (0, 2, 12), (0, 2, 15), (0, 2, 17),
    (1, 0, 0), (1, 0, 2), (1, 0, 6), (1, 0, 8), (1, 0, 12), (1, 0, 14), (1, 0, 16), (1, 1, 3),
    (1, 1, 9), (1, 1, 17), (1, 2, 0), (1, 2, 2), (1, 2, 5), (1, 2, 8), (1, 2, 11), (1, 2, 13)] : List (Cell 2 3 18)).toFinset

/-- A dismantling of `C(2,3,18)` down to `c23_18Base`. -/
def c23_18Moves : List (Cell 2 3 18) :=
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (1, 0, 3), (1, 0, 4), (1, 0, 5), (0, 0, 5),
    (0, 0, 6), (0, 0, 7), (0, 0, 8), (0, 0, 9), (1, 0, 9), (1, 0, 10), (1, 0, 11), (0, 0, 11),
    (0, 0, 12), (0, 0, 13), (1, 2, 17), (1, 2, 16), (1, 2, 15), (1, 2, 14), (1, 0, 13), (0, 2, 14),
    (0, 2, 13), (0, 1, 13), (0, 1, 12), (1, 1, 13), (1, 1, 12), (1, 1, 11), (1, 1, 10), (1, 2, 10),
    (0, 2, 10), (0, 1, 10), (0, 1, 9), (0, 1, 8), (1, 0, 7), (0, 2, 8), (0, 2, 7), (1, 2, 7),
    (1, 2, 6), (1, 1, 14), (1, 1, 7), (1, 1, 6), (1, 1, 5), (1, 1, 4), (1, 2, 4), (1, 1, 15),
    (1, 0, 1), (0, 2, 4), (0, 1, 4), (0, 1, 3), (0, 1, 2), (0, 1, 1), (1, 1, 16), (1, 1, 1),
    (0, 2, 16), (0, 1, 16), (1, 2, 12), (1, 2, 9), (1, 2, 3), (1, 2, 1), (1, 1, 8), (1, 1, 2),
    (1, 1, 0), (1, 0, 17), (1, 0, 15), (0, 2, 11), (0, 2, 5), (0, 2, 2), (0, 2, 0), (0, 1, 17),
    (0, 1, 15), (0, 1, 6), (0, 0, 16), (0, 0, 14)]

theorem c23_18_replay : replay Finset.univ c23_18Moves = some c23_18Base := by
  decide +kernel

theorem c23_18_independent : Independent c23_18Base := by
  unfold Independent; decide +kernel

theorem c23_18_card : 3 * c23_18Base.card = 2 * 3 + 3 * 18 + 18 * 2 := by
  decide +kernel

theorem c23_18_area : area c23_18Base = 65 := by
  decide +kernel

theorem c23_18_solution : IsSolution 2 3 18 c23_18Base :=
  ⟨reachable_of_replay _ c23_18_replay, c23_18_independent, c23_18_card⟩


/-- Base position `c23_21` in `C(2,3,21)`. -/
def c23_21Base : Finset (Cell 2 3 21) :=
  ([(0, 0, 0), (0, 0, 2), (0, 0, 4), (0, 0, 10), (0, 0, 16), (0, 1, 3), (0, 1, 6), (0, 1, 8),
    (0, 1, 12), (0, 1, 14), (0, 1, 18), (0, 1, 20), (0, 2, 0), (0, 2, 2), (0, 2, 5), (0, 2, 7),
    (0, 2, 9), (0, 2, 11), (0, 2, 15), (0, 2, 17), (0, 2, 19), (1, 0, 1), (1, 0, 6), (1, 0, 8),
    (1, 0, 12), (1, 0, 14), (1, 0, 18), (1, 0, 20), (1, 1, 0), (1, 1, 5), (1, 1, 9), (1, 1, 11),
    (1, 1, 15), (1, 1, 17), (1, 2, 3), (1, 2, 13), (1, 2, 20)] : List (Cell 2 3 21)).toFinset

/-- A dismantling of `C(2,3,21)` down to `c23_21Base`. -/
def c23_21Moves : List (Cell 2 3 21) :=
  [(0, 0, 20), (0, 0, 19), (0, 0, 18), (0, 0, 17), (1, 0, 17), (1, 0, 16), (1, 0, 15), (0, 0, 15),
    (0, 0, 14), (0, 0, 13), (0, 0, 12), (0, 0, 11), (1, 2, 0), (1, 0, 11), (1, 0, 10), (1, 0, 9),
    (0, 0, 9), (0, 0, 8), (0, 0, 7), (0, 0, 6), (0, 0, 5), (1, 2, 1), (1, 0, 5), (1, 0, 4),
    (1, 0, 3), (1, 0, 2), (1, 2, 2), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 2, 4), (1, 2, 5),
    (1, 2, 6), (1, 2, 7), (1, 2, 8), (1, 2, 9), (1, 2, 10), (1, 2, 11), (1, 2, 12), (0, 2, 12),
    (0, 2, 13), (0, 2, 14), (1, 2, 14), (1, 2, 15), (1, 2, 16), (1, 2, 17), (1, 2, 18), (1, 0, 19),
    (1, 0, 13), (1, 0, 7), (0, 1, 13), (1, 2, 19), (1, 1, 19), (1, 1, 16), (1, 1, 13), (1, 1, 10),
    (1, 1, 7), (1, 1, 1), (0, 2, 16), (0, 2, 10), (0, 2, 4), (0, 2, 1), (0, 1, 16), (0, 1, 10),
    (0, 1, 4), (0, 1, 1), (1, 1, 20), (1, 1, 18), (1, 1, 14), (1, 1, 12), (1, 1, 8), (1, 1, 6),
    (1, 0, 0), (0, 2, 20), (0, 2, 18), (0, 2, 8), (0, 2, 6), (0, 2, 3), (0, 1, 19), (0, 1, 17),
    (0, 1, 15), (0, 1, 11), (0, 1, 9), (0, 1, 7), (0, 1, 5), (0, 1, 2), (0, 1, 0), (0, 0, 3),
    (0, 0, 1)]

theorem c23_21_replay : replay Finset.univ c23_21Moves = some c23_21Base := by
  decide +kernel

theorem c23_21_independent : Independent c23_21Base := by
  unfold Independent; decide +kernel

theorem c23_21_card : 3 * c23_21Base.card = 2 * 3 + 3 * 21 + 21 * 2 := by
  decide +kernel

theorem c23_21_area : area c23_21Base = 77 := by
  decide +kernel

theorem c23_21_solution : IsSolution 2 3 21 c23_21Base :=
  ⟨reachable_of_replay _ c23_21_replay, c23_21_independent, c23_21_card⟩


end CubeDismantling
