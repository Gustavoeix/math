import Spec

namespace Hussain

open Finset

theorem tau_square {m : ℕ} (hm : 0 < m) :
    tau (m^2) = ∏ p ∈ m.primeFactors, (2 * m.factorization p + 1) := by
  rw [tau, Nat.card_divisors (pow_ne_zero _ hm.ne'), Nat.primeFactors_pow m (by decide),
    Nat.factorization_pow]
  simp only [Finsupp.smul_apply, smul_eq_mul]

/-- Lower bound on the next allowed prime after a prime at least q. -/
private def step (q : Nat) : Nat :=
  if q < 3 then 3 else if q < 5 then 5 else if q < 11 then 11
  else if q < 19 then 19 else 23

/-- A successful check excludes products at most B with divisor target t.
    Running out of fuel with positive budget always fails. -/
private def exclude : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, B => B == 0
  | k+1, q, t, B =>
    B == 0 || (t != 1 && (List.range 15).all fun i =>
      let e := i + 1
      t % (2*e+1) != 0 || exclude k (step q) (t / (2*e+1)) (B / q^e))

set_option maxHeartbeats 1000000 in
private theorem checked : exclude 7 2 729 50159 = true := by decide +kernel

private theorem descend {k q p i u v B : Nat} (hq : 2 ≤ q) (hp : q ≤ p)
    (hv : 0 < v) (hb : B ≤ 50159) (hprod : p^(i+1) * v ≤ B)
    (ok : exclude (k+1) q ((2*(i+1)+1)*u) B = true) :
    v ≤ B / q^(i+1) ∧ exclude k (step q) u (B / q^(i+1)) = true := by
  have h := Nat.le_trans (Nat.mul_le_mul_right v (Nat.pow_le_pow_left hp (i+1))) hprod
  have hpow := Nat.le_trans (Nat.le_mul_of_pos_right _ hv) h
  have h2 := Nat.le_trans (Nat.pow_le_pow_left hq (i+1)) hpow
  have hpos : 0 < 2^(i+1) := Nat.pow_pos (by decide)
  have hi : i < 15 := by
    apply Nat.lt_of_not_ge; intro hn
    have h16 : 65536 ≤ 2^(i+1) := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 16 ≤ i+1 by omega)
    omega
  refine ⟨(Nat.le_div_iff_mul_le (Nat.pow_pos (by omega : 0 < q))).2
    (by rw [Nat.mul_comm]; exact h), ?_⟩
  rw [exclude, Bool.or_eq_true, Bool.and_eq_true] at ok
  rcases ok with hz | ⟨_, hall⟩
  · have : B = 0 := by simpa using hz
    omega
  have hc := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
  simpa only [Nat.mul_mod_right, bne_self_eq_false, Bool.false_or,
    Nat.mul_div_cancel_left u (by omega : 0 < 2*(i+1)+1)] using hc

private theorem next_bound {q r : ℕ} (hq : 2 ≤ q) (h : q < r) (hr : r.Prime)
    (hc : r.Coprime (7*13*17)) : step q ≤ r := by
  have small : ∀ a : Fin 23, a.val.Prime → a.val.Coprime (7*13*17) →
      a.val = 2 ∨ a.val = 3 ∨ a.val = 5 ∨ a.val = 11 ∨ a.val = 19 := by decide +kernel
  by_cases hs : r < 23
  · have ht : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 11 ∨ r = 19 := small ⟨r,hs⟩ hr hc
    unfold step
    split_ifs <;> omega
  · unfold step
    split_ifs <;> omega

/-- Remove the least prime. Each successful branch still covers the actual
    remaining prime powers, even when the lower bound q is not attained. -/
private theorem sound (f : ℕ → ℕ) (k : ℕ) {q B : ℕ} {s : Finset ℕ}
    (hq : 2 ≤ q) (hb : B ≤ 50159)
    (hs : ∀ p ∈ s, q ≤ p ∧ p.Prime ∧ p.Coprime (7*13*17) ∧ 0 < f p)
    (pos : 0 < ∏ p ∈ s, p ^ f p) (fit : (∏ p ∈ s, p ^ f p) ≤ B)
    (ok : exclude k q (∏ p ∈ s, (2*f p+1)) B = true) : False := by
  induction k generalizing q B s with
  | zero =>
    have : B = 0 := by simpa [exclude] using ok
    omega
  | succ k ih =>
    have bp : B ≠ 0 := by omega
    by_cases ne : s.Nonempty
    · let p := s.min' ne
      have hp : p ∈ s := s.min'_mem ne
      obtain ⟨lo, _, _, ep⟩ := hs p hp
      obtain ⟨i, ei⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
      rw [← mul_prod_erase s (fun r => r ^ f r) hp, ei] at pos fit
      rw [← mul_prod_erase s (fun r => 2*f r+1) hp, ei] at ok
      have vpos := Nat.pos_of_mul_pos_left pos
      obtain ⟨fit', ok'⟩ := descend hq lo vpos hb fit ok
      refine ih (q := step q) (by unfold step; split_ifs <;> decide)
        ((Nat.div_le_self _ _).trans hb) ?_ vpos fit' ok'
      intro r hr
      obtain ⟨hne, hm⟩ := mem_erase.mp hr
      obtain ⟨_, pr, cr, er⟩ := hs r hm
      have lt : p < r := lt_of_le_of_ne (s.min'_le r hm) (Ne.symm hne)
      exact ⟨next_bound hq (lo.trans_lt lt) pr cr, pr, cr, er⟩
    · rw [not_nonempty_iff_eq_empty.mp ne] at ok
      simp [exclude, bp] at ok

theorem exclusion {m : ℕ} (h : Admissible 365 m) : 50160 ≤ m := by
  obtain ⟨hm, hc, ht⟩ := h
  change tau (m^2) = 729 at ht
  rw [tau_square hm] at ht
  have prod : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m :=
    Nat.factorization_prod_pow_eq_self hm.ne'
  by_contra! lt
  refine sound m.factorization 7 (q := 2) (B := 50159) (s := m.primeFactors)
    le_rfl le_rfl ?_ (by rw [prod]; exact hm) (by rw [prod]; omega) (by rw [ht]; exact checked)
  intro p hp
  obtain ⟨pr, dvd, hn⟩ := Nat.mem_primeFactors.mp hp
  exact ⟨pr.two_le, pr, hc.of_dvd_left dvd, pr.factorization_pos_of_dvd hn dvd⟩

private theorem mul_tau {a b : ℕ} (h : a.Coprime b) :
    tau (a*b) = tau a * tau b := h.card_divisors_mul

private theorem pow_tau {p i : ℕ} (h : p.Prime) : tau (p^i) = i+1 := by
  rw [tau, ← ArithmeticFunction.sigma_zero_apply,
    ArithmeticFunction.sigma_zero_apply_prime_pow h]

private theorem common : tau (2^8 * 3^2 * 5^2 * 11^2) = 243 := by
  repeat' rw [mul_tau (by decide)]
  repeat' rw [pow_tau (by decide)]

theorem minimum : IsLeast {m | Admissible 365 m} 50160 := by
  refine ⟨⟨by decide, by decide, ?_⟩, fun _ h => exclusion h⟩
  rw [show (50160 : ℕ)^2 = 2^8 * 3^2 * 5^2 * 11^2 * 19^2 by decide,
    mul_tau (by decide), common, pow_tau (by decide)]

private theorem alt : tau (34320^2) = 729 := by
  rw [show (34320 : ℕ)^2 = 2^8 * 3^2 * 5^2 * 11^2 * 13^2 by decide,
    mul_tau (by decide), common, pow_tau (by decide)]

theorem witness : Progression 365 240240 583440 789360 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · change tau (34320^2 * 7^2) = 2187
    rw [mul_tau (by decide), alt, pow_tau (by decide)]
  · change tau (34320^2 * 17^2) = 2187
    rw [mul_tau (by decide), alt, pow_tau (by decide)]
  · change tau (34320^2 * 23^2) = 2187
    rw [mul_tau (by decide), alt, pow_tau (by decide)]

theorem comparison :
    (583440 : ℕ)^2 = 340402233600 ∧ 169 * (50160 : ℕ)^2 = 425208326400 ∧
    (340402233600 : ℕ) < 425208326400 := by decide

theorem refutation : ¬ Conjecture := by
  intro conjecture
  have least := conjecture 365 (by decide) 50160 minimum
  have member : 583440^2 ∈ Middles 365 := ⟨_, _, _, witness, rfl⟩
  have bound := least.2 member
  rw [comparison.1, comparison.2.1] at bound
  exact (Nat.not_le_of_gt comparison.2.2) bound

end Hussain

#print axioms Hussain.tau_square
#print axioms Hussain.exclusion
#print axioms Hussain.minimum
#print axioms Hussain.witness
#print axioms Hussain.comparison
#print axioms Hussain.refutation
