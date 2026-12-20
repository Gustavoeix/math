import Lean

/-! A090086: an existing elementary implication about Mersenne numbers. -/
namespace A090086

set_option maxRecDepth 12000
set_option maxHeartbeats 400000
set_option exponentiation.threshold 512

/-- A decidable trial-divisor test up to the integer square root. -/
abbrev Prime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Fin (Nat.sqrt n + 1), 2 ≤ d.val → n % d.val ≠ 0

theorem prime_iff_divisors (n : Nat) :
    Prime n ↔ 2 ≤ n ∧ (∀ d : Nat, d ∣ n → d = 1 ∨ d = n) := by
  constructor
  · rintro ⟨h2,htest⟩
    refine ⟨h2, ?_⟩
    intro d hd
    have hnpos : 0 < n := by omega
    have hdpos := Nat.pos_of_dvd_of_pos hd hnpos
    have hdle := Nat.le_of_dvd hnpos hd
    by_cases h1 : d = 1
    · exact Or.inl h1
    · by_cases he : d = n
      · exact Or.inr he
      · have hd2 : 2 ≤ d := by omega
        obtain ⟨k,hk⟩ := hd
        have hk2 : 2 ≤ k := by
          by_cases hz : k = 0
          · simp [hz] at hk
            omega
          · by_cases ho : k = 1
            · simp [ho] at hk
              omega
            · omega
        by_cases hb : d < n.sqrt+1
        · exact False.elim (htest ⟨d,hb⟩ hd2
            (Nat.dvd_iff_mod_eq_zero.1 ⟨k,hk⟩))
        · by_cases hc : k < n.sqrt+1
          · have hdvk : k ∣ n := ⟨d, hk.trans (Nat.mul_comm d k)⟩
            exact False.elim (htest ⟨k,hc⟩ hk2 (Nat.dvd_iff_mod_eq_zero.1 hdvk))
          · have hh := Nat.mul_le_mul
                (show n.sqrt+1 ≤ d by omega) (show n.sqrt+1 ≤ k by omega)
            rw [← hk] at hh
            have hn := Nat.lt_succ_sqrt n
            change n < (n.sqrt+1)*(n.sqrt+1) at hn
            omega
  · rintro ⟨h2,hall⟩
    refine ⟨h2, ?_⟩
    intro d hd he
    have hdvd := Nat.dvd_iff_mod_eq_zero.2 he
    have hh := Nat.mul_le_mul
      (show d.val ≤ n.sqrt by omega) (show d.val ≤ n.sqrt by omega)
    have hsq := Nat.sqrt_le n
    have hstrong := Nat.mul_le_mul hd (show d.val ≤ d.val by omega)
    have hlt : d.val < n := by omega
    rcases hall d.val hdvd with h | h <;> omega

def IsFermatPseudoprime (b n : Nat) : Prop :=
  2 ≤ n ∧ ¬ Prime n ∧ b^(n-1)%n=1

def LeastFermatPseudoprime (b n : Nat) : Prop :=
  IsFermatPseudoprime b n ∧ ∀ u : Nat, IsFermatPseudoprime b u → n ≤ u

theorem universalWitness (p : Nat) : IsFermatPseudoprime (2^p) 341 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  change (2 ^ p)^340 % 341 = 1
  calc
    (2^p)^340 % 341 = (2^10)^(34*p) % 341 := by
      rw [← Nat.pow_mul, ← Nat.pow_mul]
      rw [show p*340 = 10*(34*p) by omega]
    _ = 1 := by
      rw [Nat.pow_mod, show (2^10 : Nat) % 341 = 1 by decide +kernel]
      simp

theorem least_exists_of_witness (b w : Nat) (hw : IsFermatPseudoprime b w) :
    ∃ n : Nat, LeastFermatPseudoprime b n := by
  induction w using Nat.strongRecOn with
  | ind w ih =>
    by_cases h : ∃ n : Nat, n < w ∧ IsFermatPseudoprime b n
    · obtain ⟨n,hn,hnp⟩ := h
      exact ih n hn hnp
    · refine ⟨w,hw,?_⟩
      intro n hn
      by_cases hc : w ≤ n
      · exact hc
      · exact False.elim (h ⟨n,by omega,hn⟩)

theorem least_exists_for_powers (p : Nat) :
    ∃ n : Nat, LeastFermatPseudoprime (2^p) n :=
  least_exists_of_witness _ _ (universalWitness p)

theorem witness11 : IsFermatPseudoprime (2^11) 69 := by
  unfold IsFermatPseudoprime
  decide +kernel

theorem smallPrimeClassification (p : Nat) (hp : Prime p) (hlo : 2 ≤ p) (hhi : p ≤ 18) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 := by
  have hh : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨
      p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 ∨ p = 18 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel | (exact False.elim ((by decide +kernel : ¬ Prime _) hp))

theorem article {p : Nat} (hp : Prime p) (h : LeastFermatPseudoprime (2^p) (p*p)) :
    Prime (2^p-1) := by
  have h341 := h.2 341 (universalWitness p)
  have hp18 : p ≤ 18 := by
    by_cases hsmall : p ≤ 18
    · exact hsmall
    · have hp19 : 19 ≤ p := by omega
      have hsq : 361 ≤ p*p := Nat.mul_le_mul hp19 hp19
      omega
  have hchoices := smallPrimeClassification p hp hp.1 hp18
  rcases hchoices with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have h69 := h.2 69 witness11
    omega
  · decide +kernel
  · decide +kernel

#print axioms prime_iff_divisors
#print axioms universalWitness
#print axioms least_exists_for_powers
#print axioms article
end A090086
