import Lean

/-!
# A134460: the unique gap congruent to 2 modulo 4

The primality predicate below uses the usual trial-divisor characterization.
A consecutive pair is defined directly rather than by assuming there are infinitely
many prime values of the polynomial.
-/

namespace A134460

def Prime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Nat, 2 ≤ d → d < n → n % d ≠ 0

theorem prime_iff_divisors (n : Nat) :
    Prime n ↔ 2 ≤ n ∧ (∀ d : Nat, d ∣ n → d = 1 ∨ d = n) := by
  constructor
  · rintro ⟨h2,hprime⟩
    refine ⟨h2, ?_⟩
    intro d hd
    have hnpos : 0 < n := by omega
    have hdpos := Nat.pos_of_dvd_of_pos hd hnpos
    have hdle := Nat.le_of_dvd hnpos hd
    by_cases h1 : d = 1
    · exact Or.inl h1
    · by_cases he : d = n
      · exact Or.inr he
      · exact False.elim (hprime d (by omega) (by omega)
          (Nat.dvd_iff_mod_eq_zero.1 hd))
  · rintro ⟨h2,hall⟩
    refine ⟨h2, ?_⟩
    intro d hd hlt hzero
    have hdvd := Nat.dvd_iff_mod_eq_zero.2 hzero
    rcases hall d hdvd with he | he <;> omega

def triShift (n : Nat) : Nat := n * (n + 1) / 2 + 1

def Hit (n : Nat) : Prop := Prime (triShift n)

def Consecutive (u v : Nat) : Prop :=
  0 < u ∧ u < v ∧ Hit u ∧ Hit v ∧
    ∀ w : Nat, u < w → w < v → ¬ Hit w

theorem hitOne : Hit 1 := by
  change Prime 2
  constructor
  · decide
  · intro d hd hlt
    omega

theorem notHitTwo : ¬ Hit 2 := by
  change ¬ Prime 4
  intro h
  exact h.2 2 (by decide) (by decide) rfl

theorem hitThree : Hit 3 := by
  change Prime 7
  constructor
  · decide
  · intro d hd hlt
    have hc : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide

theorem firstPair : Consecutive 1 3 := by
  refine ⟨by decide, by decide, hitOne, hitThree, ?_⟩
  intro w hl hr
  have hw : w = 2 := by omega
  exact hw ▸ notHitTwo

theorem hitResidues {n : Nat} (hn : 1 < n) (hp : Hit n) :
    n % 4 = 0 ∨ n % 4 = 3 := by
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n + 1 := by omega
  have hprod : 6 ≤ n * (n + 1) := Nat.mul_le_mul hn2 hn3
  have hlt : 2 < triShift n := by
    unfold triShift
    omega
  have hodd : triShift n % 2 ≠ 0 := hp.2 2 (by decide) hlt
  have heven : n * (n + 1) % 2 = 0 := by
    rw [Nat.mul_mod]
    have hnmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hnmod with h | h
    · simp [h]
    · have hnext : (n + 1) % 2 = 0 := by omega
      rw [h, hnext]
  have hfour : n * (n + 1) % 4 = 0 := by
    unfold triShift at hodd
    omega
  rw [Nat.mul_mod] at hfour
  have hm : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hm with h | h | h | h
  · exact Or.inl h
  · have hnext : (n + 1) % 4 = 2 := by omega
    rw [h, hnext] at hfour
    omega
  · have hnext : (n + 1) % 4 = 3 := by omega
    rw [h, hnext] at hfour
    omega
  · exact Or.inr h

theorem laterGapResidues {u v : Nat} (hu : 1 < u) (h : u < v)
    (hpu : Hit u) (hpv : Hit v) :
    (v-u) % 4 = 0 ∨ (v-u) % 4 = 1 ∨ (v-u) % 4 = 3 := by
  have hv : 1 < v := by omega
  rcases hitResidues hu hpu with hh | hh <;>
    rcases hitResidues hv hpv with hj | hj <;> omega

theorem uniqueGap {u v : Nat} (h : Consecutive u v) :
    (v-u) % 4 = 2 ↔ u = 1 ∧ v = 3 := by
  rcases h with ⟨hpos, hlt, hu, hv, hmid⟩
  constructor
  · intro hgap
    have hsmall : u = 1 := by
      by_cases heq : u = 1
      · exact heq
      · have hgt : 1 < u := by omega
        have r := laterGapResidues hgt hlt hu hv
        omega
    subst u
    have hvnot : v ≠ 2 := by
      intro h2
      subst v
      exact notHitTwo hv
    have hvge : 3 ≤ v := by omega
    by_cases hvle : v ≤ 3
    · exact ⟨rfl, by omega⟩
    · exact False.elim (hmid 3 (by decide) (by omega) hitThree)
  · rintro ⟨rfl, rfl⟩
    decide

theorem article :
    Consecutive 1 3 ∧ (3-1 : Nat) = 2 ∧
      (∀ u v : Nat, Consecutive u v → ((v-u) % 4 = 2 ↔ u = 1 ∧ v = 3)) :=
  ⟨firstPair, rfl, fun _ _ h => uniqueGap h⟩

#print axioms prime_iff_divisors
#print axioms article
end A134460
