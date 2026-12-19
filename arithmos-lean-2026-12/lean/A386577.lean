import Lean

namespace A386577

/-- Every binary word of the requested length, each once. -/
def words : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (words n).flatMap (fun w => [false :: w, true :: w])

/-- Number of adjacent pairs of identical symbols. -/
def adjacent : List Bool → Nat
  | a :: b :: t => (if a == b then 1 else 0) + adjacent (b :: t)
  | _ => 0

/-- Row indexed by 2^10 * 3^3: false represents 2, true represents 3. -/
def row (k : Nat) : Nat :=
  ((words 13).filter (fun w => (w.count true == 3) && (adjacent w == k))).length

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valleyValues : row 6 = 84 ∧ row 7 = 72 ∧ row 8 = 81 := by
  decide +revert

/-- A unimodal row cannot have a strict valley at three consecutive positions. -/
def Unimodal (f : Nat → Nat) : Prop :=
  ∃ m, (∀ i, i < m → f i ≤ f (i + 1)) ∧
       (∀ i, m ≤ i → f (i + 1) ≤ f i)

theorem counterexample : ¬ Unimodal row := by
  intro ⟨m, inc, dec⟩
  have ⟨h6, h7, h8⟩ := valleyValues
  by_cases hm : 6 < m
  · have h := inc 6 hm
    change row 6 ≤ row 7 at h
    omega
  · have h := dec 7 (by omega)
    change row 8 ≤ row 7 at h
    omega

#print axioms A386577.counterexample
end A386577
