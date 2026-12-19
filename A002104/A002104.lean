import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic

/-! The exact prime-power congruences of the A002104 manuscript. -/
namespace A002104
set_option maxHeartbeats 1000000
open scoped BigOperators

def b : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1)*b n+1

def a : ℕ → ℕ
  | 0 => 0
  | n+1 => a n+b n

def term (M i : ℕ) : ℕ := M.choose (i+1) * i.factorial

theorem b_falling (n : ℕ) : b n = ∑ j ∈ Finset.range (n+1), n.descFactorial j := by
  induction n with
  | zero => simp [b]
  | succ n ih =>
    rw [b, ih]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.succ_descFactorial_succ, Nat.descFactorial_zero]
    rw [Finset.mul_sum]

theorem a_binomial (n : ℕ) : a n = ∑ i ∈ Finset.range n, term n i := by
  induction n with
  | zero => simp [a]
  | succ n ih =>
    rw [a, ih, b_falling]
    have hzero : term n n = 0 := by simp [term]
    rw [← add_zero (∑ i ∈ Finset.range n, term n i), ← hzero, ← Finset.sum_range_succ,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [term, term, Nat.choose_succ_succ, Nat.descFactorial_eq_factorial_mul_choose]
    ring

theorem b_period (M n : ℕ) : Nat.ModEq M (b (n+M)) (b n) := by
  induction n with
  | zero =>
    simp only [Nat.zero_add, b]
    cases M with
    | zero => exact Nat.ModEq.rfl
    | succ M =>
      change Nat.ModEq (M+1) ((M+1)*b M+1) 1
      have h : Nat.ModEq (M+1) (M+1) 0 := (dvd_refl _).modEq_zero_nat
      simpa only [Nat.zero_mul, Nat.zero_add] using (h.mul_right (b M)).add_right 1
  | succ n ih =>
    rw [show n+1+M=n+M+1 by omega, b, b]
    have h : Nat.ModEq M (n+M+1) (n+1) := by
      have hh : Nat.ModEq M M 0 := (dvd_refl _).modEq_zero_nat
      simpa only [Nat.zero_add, Nat.add_left_comm, Nat.add_comm] using (hh.add_right n).add_right 1
    exact (h.mul ih).add_right 1

theorem one_block (M n : ℕ) : Nat.ModEq M (a (n+M)) (a n+a M) := by
  induction n with
  | zero => simp [a, Nat.ModEq]
  | succ n ih =>
    rw [show n+1+M=n+M+1 by omega, a, a]
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih.add (b_period M n)

theorem blocks (M n m : ℕ) : Nat.ModEq M (a (n+m*M)) (a n+m*a M) := by
  induction m with
  | zero => simp [Nat.ModEq]
  | succ m ih =>
    rw [show n+(m+1)*M=n+m*M+M by ring]
    have h := (one_block M (n+m*M)).trans (ih.add_right (a M))
    simpa only [Nat.add_mul, Nat.one_mul, Nat.add_assoc] using h

private theorem factorial_dvd_desc (M i : ℕ) :
    i.factorial ∣ (M-1).descFactorial i := by
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  exact dvd_mul_right _ _

private theorem mul_term (M i : ℕ) (hm : 0 < M) :
    (i+1)*term M i = M * (M-1).descFactorial i := by
  have h : (M-1)+1=M := by omega
  have ee := Nat.succ_descFactorial_succ (M-1) i
  rw [h] at ee
  rw [← ee, Nat.descFactorial_eq_factorial_mul_choose, Nat.factorial_succ, term]
  ring

private theorem factors_dvd_factorial {a b N : ℕ}
    (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ N) (hb' : b ≤ N) (hab : a ≠ b) :
    a*b ∣ N.factorial := by
  rw [Nat.factorial_eq_prod_range_add_one]
  have hsub : ({a-1,b-1} : Finset ℕ) ⊆ Finset.range N := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]
    rcases hi with rfl | rfl <;> omega
  have hne : a-1 ≠ b-1 := by omega
  have h := Finset.prod_dvd_prod_of_subset _ _ (fun i : ℕ => i+1) hsub
  have hins : a-1 ∉ ({b-1} : Finset ℕ) := by simpa only [Finset.mem_singleton] using hne
  rw [Finset.prod_insert hins, Finset.prod_singleton] at h
  simpa only [show a-1+1=a by omega, show b-1+1=b by omega] using h

private theorem composite_dvd_factorial (j : ℕ) (hj : 1 < j)
    (hcomp : ¬j.Prime) (hfour : j ≠ 4) : j ∣ (j-1).factorial := by
  let c := j.minFac
  have hcp : c.Prime := Nat.minFac_prime (by omega)
  have hc : 2 ≤ c := hcp.two_le
  obtain ⟨d, hd⟩ := Nat.minFac_dvd j
  change j=c*d at hd
  have hd2 : 2 ≤ d := by
    by_contra! h
    have hh : d=0 ∨ d=1 := by omega
    rcases hh with rfl | rfl
    · simp at hd
      omega
    · simp at hd
      exact hcomp (hd ▸ hcp)
  by_cases hcd : c=d
  · have h3 : 3 ≤ c := by
      by_contra! hn
      have h2 : c=2 := by omega
      exact hfour (by simpa [← hcd, h2] using hd)
    have hl : 3*c ≤ j := by rw [hd, ← hcd]; exact Nat.mul_le_mul_right c h3
    have hlt : 2*c < j := by omega
    have hh := factors_dvd_factorial (a:=c) (b:=2*c) (N:=j-1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have hz : j ∣ c*(2*c) := by
      use 2
      rw [hd, ← hcd]
      ring
    exact dvd_trans hz hh
  · have hl : c*2 ≤ j := hd ▸ Nat.mul_le_mul_left c hd2
    have hr : 2*d ≤ j := by rw [hd]; exact Nat.mul_le_mul_right d hc
    rw [hd] at ⊢
    exact factors_dvd_factorial (by omega) (by omega) (by omega) (by omega) hcd

private theorem vanishes (p k i : ℕ) (hp : p.Prime) (hpidx : i+1 ≠ p)
    (hfidx : i+1 ≠ 4) :
    p^k ∣ term (p^k) i := by
  let M := p^k
  have hM : 0 < M := pow_pos hp.pos _
  have hmul := mul_term M i hM
  by_cases hi : i=0
  · subst i
    simp [term]
  by_cases hpr : (i+1).Prime
  · have hc₀ : (i+1).Coprime p :=
      hpr.coprime_iff_not_dvd.mpr fun h =>
        hpidx ((Nat.prime_dvd_prime_iff_eq hpr hp).mp h)
    have hc : M.Coprime (i+1) := hc₀.symm.pow_left k
    have hd : M ∣ (i+1)*term M i := by rw [hmul]; exact dvd_mul_right _ _
    exact hc.dvd_of_dvd_mul_left hd
  · have hfac := composite_dvd_factorial (i+1) (by omega) hpr hfidx
    have hclean : i+1 ∣ (M-1).descFactorial i := by
      exact dvd_trans (by simpa using hfac) (factorial_dvd_desc M i)
    obtain ⟨c,hc⟩ := hclean
    have he : (i+1)*term M i = (i+1)*(M*c) := by rw [hmul,hc]; ring
    have he' : term M i = M*c := Nat.eq_of_mul_eq_mul_left (by omega) he
    exact ⟨c,he'⟩

private theorem desc_mod (M l D : ℕ) (hD : D ∣ M) (hl : l ≤ M-1) :
    ((M-1).descFactorial l : ZMod D) = (-1)^l * (l.factorial : ZMod D) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hM' : 1 ≤ M := by omega
    have hl' : l ≤ M-1 := by omega
    have hz : (M : ZMod D) = 0 := (ZMod.natCast_eq_zero_iff M D).mpr hD
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hl', Nat.cast_sub hM',
      Nat.cast_one, hz, ih hl', pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    ring

private theorem term_prime (p k : ℕ) (hp : p.Prime) :
    term (p^(k+1)) (p-1) =
      p^k*(p^(k+1)-1).descFactorial (p-1) := by
  have he := mul_term (p^(k+1)) (p-1) (pow_pos hp.pos _)
  rw [Nat.sub_add_cancel (show 1 ≤ p from hp.pos)] at he
  apply Nat.eq_of_mul_eq_mul_left hp.pos
  exact he.trans (by rw [← Nat.mul_assoc, ← pow_succ' p k])

private theorem odd_survivor (p k : ℕ) (hp : p.Prime) (hOdd : Odd p) :
    p^(k+1) ∣ term (p^(k+1)) (p-1)+p^k := by
  have hdp : p ∣ p^(k+1) := dvd_pow_self p (by omega)
  have hpow : p ≤ p^(k+1) := Nat.le_of_dvd (pow_pos hp.pos _) hdp
  let : Fact p.Prime := ⟨hp⟩
  have hEven : Even (p-1) := Nat.even_iff.mpr (by have := Nat.odd_iff.mp hOdd; omega)
  have hd : ((p^(k+1)-1).descFactorial (p-1) : ZMod p) = -1 := by
    rw [desc_mod _ _ _ hdp (by omega), hEven.neg_one_pow, one_mul, ZMod.wilsons_lemma]
  have hz : p ∣ (p^(k+1)-1).descFactorial (p-1)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp [hd]
  rw [term_prime p k hp, ← mul_add_one, pow_succ]
  exact Nat.mul_dvd_mul_left _ hz

private theorem two_survivor (k : ℕ) :
    2^(k+2) ∣ term (2^(k+2)) 1 + 2^(k+1) := by
  let M:=2^(k+2)
  have hm : 0 < M := by positivity
  have hd : 2 ∣ M := dvd_pow_self _ (by omega)
  have h2 : 2 ≤ M := Nat.le_of_dvd hm hd
  have h : (M-1).descFactorial 1 + 1 = M := by
    rw [Nat.descFactorial_one]; omega
  change M ∣ term (2^((k+1)+1)) (2-1) + 2^(k+1)
  rw [term_prime 2 (k+1) Nat.prime_two]
  change M ∣ 2^(k+1)*(M-1).descFactorial 1+2^(k+1)
  rw [← mul_add_one,h]
  exact dvd_mul_left _ _

private theorem four_survivor (k : ℕ) :
    Nat.ModEq (2^(k+2)) (term (2^(k+2)) 3) (2^(k+1)) := by
  let M:=2^(k+2)
  have hm : 0 < M := by positivity
  have hM : M=2^k*4 := by simp [M,pow_add]
  have hd : 4 ∣ M := hM ▸ dvd_mul_left 4 (2^k)
  have h4 : 4 ≤ M := Nat.le_of_dvd hm hd
  have he := mul_term M 3 hm
  have he' : term M 3=2^k*(M-1).descFactorial 3 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 4 by decide)
    change (3+1)*term M 3=4*(2^k*(M-1).descFactorial 3)
    rw [he,hM]
    ring
  have hr : Nat.ModEq 4 ((M-1).descFactorial 3) 2 := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [desc_mod _ _ _ hd (by omega)]
    decide
  change Nat.ModEq M (term M 3) (2^(k+1))
  rw [he', hM, pow_succ]
  simpa only [hM] using hr.mul_left' (2^k)

private theorem odd_block (p k : ℕ) (hp : p.Prime) (ho : Odd p) :
    p^(k+1) ∣ a (p^(k+1))+p^k := by
  let M:=p^(k+1)
  have hpM : p ≤ M := Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self _ (by omega))
  have hp4 : p ≠ 4 := by
    intro h
    rw [h] at hp
    exact (by decide : ¬ Nat.Prime 4) hp
  let z : ZMod M := ∑ i ∈ Finset.range M, (term M i : ZMod M)
  have hz : z = (term M (p-1) : ZMod M) := by
    apply Finset.sum_eq_single_of_mem (p-1) (Finset.mem_range.mpr ((Nat.sub_lt hp.pos (by decide)).trans_le hpM))
    intro i hi hi'
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    by_cases hf : i+1=4
    · have h : i=3 := by omega
      subst i
      -- The exceptional composite 4 is harmless for odd p by coprimality.
      have hc4 : M.Coprime 4 := by
        have h : p.Coprime 2 := ho.coprime_two_right
        simpa only [show 2^2=4 by decide] using (h.pow_left (k+1)).pow_right 2
      apply hc4.dvd_of_dvd_mul_left
      rw [show 4=3+1 by decide, mul_term M 3 (pow_pos hp.pos _)]
      exact dvd_mul_right _ _
    · exact vanishes p (k+1) i hp (by omega) hf
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_add,a_binomial,Nat.cast_sum]
  change z+(p^k : ℕ)=0
  rw [hz, ← Nat.cast_add]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr (odd_survivor p k hp ho)

private theorem two_block (k : ℕ) : 2^(k+2) ∣ a (2^(k+2)) := by
  let M:=2^(k+2)
  have hM : 4 ≤ M := by
    rw [show M=2^k*4 by simp [M,pow_add]]
    have h : 0 < (2 : ℕ)^k := by positivity
    omega
  have hsub : ({1,3} : Finset ℕ) ⊆ Finset.range M := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rw [Finset.mem_range]
    rcases hi with rfl | rfl <;> omega
  have heq :
      ∑ i ∈ ({1,3} : Finset ℕ), (term M i : ZMod M) =
      ∑ i ∈ Finset.range M, (term M i : ZMod M) := by
    apply Finset.sum_subset hsub
    intro i hi hz
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hz
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    exact vanishes 2 (k+2) i Nat.prime_two (by omega) (by omega)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [a_binomial,Nat.cast_sum,← heq]
  simp only [Finset.sum_insert (by decide : 1 ∉ ({3} : Finset ℕ)),
    Finset.sum_singleton]
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (four_survivor k),← Nat.cast_add]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr (two_survivor k)

theorem odd_prime_congruence (p k n m : ℕ) (hp : p.Prime) (ho : Odd p) (hk : 1 ≤ k) :
    Nat.ModEq (p^k) (a (n+m*p^k)+m*p^(k-1)) (a n) := by
  obtain ⟨h,rfl⟩ : ∃ h, k=h+1 := ⟨k-1,by omega⟩
  rw [Nat.add_sub_cancel]
  have h₁ := (blocks (p^(h+1)) n m).add_right (m*p^h)
  have h₂ := ((odd_block p h hp ho).modEq_zero_nat.mul_left m).add_left (a n)
  rw [mul_add,mul_zero,add_zero,← add_assoc] at h₂
  exact h₁.trans h₂

theorem two_power_congruence (k n m : ℕ) (hk : 2 ≤ k) :
    Nat.ModEq (2^k) (a (n+m*2^k)) (a n) := by
  obtain ⟨h,rfl⟩ : ∃ h, k=h+2 := ⟨k-2,by omega⟩
  have hh := ((two_block h).modEq_zero_nat.mul_left m).add_left (a n)
  rw [mul_zero,add_zero] at hh
  exact (blocks (2^(h+2)) n m).trans hh

#print axioms A002104.a_binomial
#print axioms A002104.odd_prime_congruence
#print axioms A002104.two_power_congruence

end A002104
