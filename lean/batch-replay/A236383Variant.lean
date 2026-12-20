import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push

namespace A236383Variant

private theorem dyadicFactor : ∀ n : Nat, 0 < n → ∃ a r : Nat, n = 2 ^ a * (2 * r + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hodd : n % 2 = 1
    · exact ⟨0, n / 2, by simp; omega⟩
    · have hsmall : n / 2 < n := by omega
      have hpos : 0 < n / 2 := by omega
      obtain ⟨a, r, hr⟩ := ih (n / 2) hsmall hpos
      refine ⟨a + 1, r, ?_⟩
      calc
        n = (n / 2) * 2 := by omega
        _ = (2 ^ a * (2 * r + 1)) * 2 := congrArg (fun x : Nat => x * 2) hr
        _ = 2 ^ (a + 1) * (2 * r + 1) := by
          rw [Nat.pow_succ]
          ac_rfl

private theorem powerResiduePositive (a : Nat) :
    (10 ^ (2 ^ (a + 1)) : Nat) % 28 = 4 ∨
      (10 ^ (2 ^ (a + 1)) : Nat) % 28 = 16 := by
  induction a with
  | zero => decide
  | succ a ih =>
    have h : (10 ^ 2 ^ (a + 1 + 1) : Nat) =
        (10 ^ 2 ^ (a + 1)) * (10 ^ 2 ^ (a + 1)) := by
      rw [Nat.pow_succ 2 (a + 1), Nat.pow_mul, Nat.pow_two]
    rw [h, Nat.mul_mod]
    rcases ih with h4 | h16
    · rw [h4]
      decide
    · rw [h16]
      decide

private theorem denomResidue (a : Nat) :
    (10 ^ (2 ^ a) + 1 : Nat) % 28 = 11 ∨
      (10 ^ (2 ^ a) + 1 : Nat) % 28 = 5 ∨
      (10 ^ (2 ^ a) + 1 : Nat) % 28 = 17 := by
  cases a with
  | zero => decide
  | succ a =>
    rw [Nat.add_mod]
    rcases powerResiduePositive a with h | h
    · right; left
      rw [h]
    · right; right
      rw [h]

/-- Quadratic reciprocity implies that the Jacobi symbol depends on the odd
denominator only through its residue modulo 28 here. -/
private theorem denominatorJacobi (a : Nat) :
    jacobiSym 7 (10 ^ (2 ^ a) + 1) = -1 := by
  let D : Nat := 10 ^ (2 ^ a) + 1
  have hres : D % 28 = 11 ∨ D % 28 = 5 ∨ D % 28 = 17 := denomResidue a
  have hodd : Odd D := by
    refine ⟨D / 2, ?_⟩
    rcases hres with h | h | h <;> omega
  change jacobiSym 7 D = -1
  rw [jacobiSym.mod_right 7 hodd]
  change jacobiSym 7 (D % 28) = -1
  rcases hres with h | h | h
  · rw [h]
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    rw [← jacobiSym.legendreSym.to_jacobiSym 11, legendreSym.eq_neg_one_iff]
    change ¬ ∃ x : ZMod 11, (7 : ZMod 11) = x * x
    decide
  · rw [h]
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    rw [← jacobiSym.legendreSym.to_jacobiSym 5, legendreSym.eq_neg_one_iff]
    change ¬ ∃ x : ZMod 5, (7 : ZMod 5) = x * x
    decide
  · rw [h]
    let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
    rw [← jacobiSym.legendreSym.to_jacobiSym 17, legendreSym.eq_neg_one_iff]
    change ¬ ∃ x : ZMod 17, (7 : ZMod 17) = x * x
    decide

/-- No square is the concatenation of equal-length decimal blocks
whose right block exceeds the left by 7. The theorem does not need
the usual digit-range restrictions on the left and right blocks. -/
theorem no_square_split_gap_seven (d x u : Nat) (hd : 0 < d) :
    u ^ 2 ≠ x * 10 ^ d + (x + 7) := by
  intro h
  obtain ⟨a, r, hr⟩ := dyadicFactor d hd
  let D : Nat := 10 ^ (2 ^ a) + 1
  have baseZero := ZMod.natCast_self D
  change ((↑(10 ^ (2 ^ a) + 1 : Nat) : ZMod D) = 0) at baseZero
  push_cast at baseZero
  have baseNeg : (10 : ZMod D) ^ (2 ^ a) = -1 := by
    linear_combination baseZero
  have powerNeg : (10 : ZMod D) ^ d = -1 := by
    rw [hr, pow_mul, baseNeg, pow_succ, pow_mul]
    simp
  have he := congrArg (fun j : Nat => (j : ZMod D)) h
  push_cast at he
  rw [powerNeg] at he
  have hs : (u : ZMod D) ^ 2 = 7 := by
    linear_combination he
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one (denominatorJacobi a)
  refine ⟨(u : ZMod D), ?_⟩
  simpa [pow_two] using hs.symm

#print axioms no_square_split_gap_seven

end A236383Variant
