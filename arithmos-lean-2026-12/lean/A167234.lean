import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace A167234
def Separates (n k : Nat) : Prop :=
  ∀ a b, a ∣ n → b ∣ n → a ≡ b [MOD k] → a=b

def Exact (n k : Nat) : Prop :=
  0 < k ∧ Separates n k ∧ ∀ j, 0<j → j<k → ¬ Separates n j

private theorem prime_class {p k : Nat} (hp : p.Prime) (hk : 2<k)
    (h : p ≡ 2 [MOD k]) : Separates p k := by
  have hfalse : ¬ (1 ≡ p [MOD k]) := by
    intro h1
    have hh := h1.trans h
    have he : (1:Nat)=2 := hh.eq_of_lt_of_lt (by omega) hk
    omega
  intro a b ha hb hab
  rcases hp.eq_one_or_self_of_dvd a ha with rfl|rfl <;>
    rcases hp.eq_one_or_self_of_dvd b hb with rfl|rfl
  · rfl
  · exact (hfalse hab).elim
  · exact (hfalse hab.symm).elim
  · rfl


private theorem prime_not_dvd_factorial {k j : Nat} (hk : k.Prime) (h : j<k) :
    ¬ k∣j.factorial := by
  induction j with
  | zero => simpa using hk.not_dvd_one
  | succ j ih =>
    rw [Nat.factorial_succ,hk.dvd_mul]
    rintro (hDiv|hDiv)
    · have hh := Nat.le_of_dvd (by omega : 0<j+1) hDiv
      omega
    · exact (ih (by omega)) hDiv

/-- The prime values k>2 occur for infinitely many prime arguments. -/
theorem prime_k_unbounded {k : Nat} (hk : k.Prime) (hk2 : 2<k) (bound : Nat) :
    ∃ n>bound, n.Prime ∧ Exact n k := by
  let F := (k-1).factorial
  have hF : 0<F := Nat.factorial_pos _
  have hkF : F.Coprime k := ((hk.coprime_iff_not_dvd).mpr (prime_not_dvd_factorial hk (by omega))).symm
  let r := Nat.chineseRemainder hkF 1 2
  have hrF : (r:Nat).Coprime F := by
    change Nat.gcd (r:Nat) F = 1
    rw [r.prop.1.gcd_eq]
    simp
  have hrk : (r:Nat).Coprime k := by
    change Nat.gcd (r:Nat) k = 1
    rw [r.prop.2.gcd_eq]
    exact (Nat.coprime_of_lt_prime (by decide) hk2 hk).symm
  obtain ⟨p,hp,hpp,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq bound
    (q:=F*k) (a:=r) (by positivity) (Nat.coprime_mul_iff_right.mpr ⟨hrF,hrk⟩)
  have hpF := (hmod.of_dvd (dvd_mul_right F k)).trans r.prop.1
  have hpk := (hmod.of_dvd (dvd_mul_left k F)).trans r.prop.2
  refine ⟨p,hp,hpp,by omega,prime_class hpp hk2 hpk,?_⟩
  intro j hj hlt hsep
  have hDF : j∣F := Nat.dvd_factorial hj (by omega)
  have hcol := hpF.of_dvd hDF
  have he := hsep p 1 dvd_rfl (one_dvd _) hcol
  have hp2 := hpp.two_le
  omega

private theorem divisors_two_prime {p d : Nat} (hp : p.Prime) (hd : d∣2*p) :
    d=1 ∨ d=2 ∨ d=p ∨ d=2*p := by
  obtain ⟨w,hw⟩ := hd
  have hpd : p∣d*w := hw ▸ dvd_mul_left p 2
  rcases hp.dvd_mul.mp hpd with ⟨j,hj⟩ | ⟨j,hj⟩
  · have h : p*2=p*(j*w) := by rw [hj] at hw; simpa [mul_assoc,mul_comm,mul_left_comm] using hw
    have hj2 : j∣2 := ⟨w,Nat.eq_of_mul_eq_mul_left hp.pos h⟩
    rcases Nat.prime_two.eq_one_or_self_of_dvd j hj2 with hj1|hj2
    · exact Or.inr (Or.inr (Or.inl (by simp [hj,hj1])))
    · exact Or.inr (Or.inr (Or.inr (by simp [hj,hj2,mul_comm])))
  · have h : p*2=p*(d*j) := by rw [hj] at hw; simpa [mul_assoc,mul_comm,mul_left_comm] using hw
    have hd2 : d∣2 := ⟨j,Nat.eq_of_mul_eq_mul_left hp.pos h⟩
    rcases Nat.prime_two.eq_one_or_self_of_dvd d hd2 with h1|h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)

theorem six_unbounded (bound : Nat) : ∃ n>bound, Exact n 6 := by
  obtain ⟨p,hp,hpp,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (bound+11)
    (q:=30) (a:=11) (by decide) (by decide)
  have hmodp : p%30=11 := hmod
  have hmod6 : p%6=5 := by omega
  have hmod2 : p%2=1 := by omega
  have hmod5 : p%5=1 := by omega
  have hmod23 : (2*p)%3=1 := by omega
  have hmod24 : (2*p)%4=2 := by omega
  refine ⟨2*p,by omega,by decide,?_,?_⟩
  · intro a b ha hb he
    rcases divisors_two_prime hpp ha with rfl|rfl|rfl|rfl <;>
      rcases divisors_two_prime hpp hb with rfl|rfl|rfl|rfl <;>
      simp only [Nat.ModEq] at he <;> omega
  · intro j hj hj6 hsep
    have cases : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · have h := hsep 1 (2*p) (one_dvd _) dvd_rfl Nat.modEq_one
      omega
    · have h := hsep 1 p (one_dvd _) (dvd_mul_left p 2) (by simpa [Nat.ModEq] using hmod2.symm)
      omega
    · have h := hsep 1 (2*p) (one_dvd _) dvd_rfl (by simpa [Nat.ModEq] using hmod23.symm)
      omega
    · have h := hsep 2 (2*p) (dvd_mul_right 2 p) dvd_rfl (by simpa [Nat.ModEq] using hmod24.symm)
      omega
    · have h := hsep 1 p (one_dvd _) (dvd_mul_left p 2) (by simpa [Nat.ModEq] using hmod5.symm)
      omega

theorem one_only {n : Nat} (h : Exact n 1) : n=1 := by
  exact h.2.1 n 1 dvd_rfl (one_dvd _) Nat.modEq_one

theorem two_only {n : Nat} (hn : 0<n) (h : Exact n 2) : n=2 := by
  by_cases hEven : n%2=0
  · exact (h.2.1 2 n (Nat.dvd_iff_mod_eq_zero.mpr hEven) dvd_rfl (by simpa [Nat.ModEq] using hEven.symm)).symm
  · have hOdd : n%2=1 := by omega
    have h1 := h.2.1 n 1 dvd_rfl (one_dvd _) (by simpa [Nat.ModEq] using hOdd)
    have hs : Separates n 1 := by
      subst n
      intro a b ha hb _
      exact (Nat.dvd_one.mp ha).trans (Nat.dvd_one.mp hb).symm
    exact (h.2.2 1 (by decide) (by decide) hs).elim

#print axioms prime_k_unbounded
#print axioms six_unbounded
#print axioms one_only
#print axioms two_only

theorem exact_one_iff (n : Nat) : Exact n 1 ↔ n=1 := by
  constructor
  · exact one_only
  · rintro rfl
    refine ⟨by decide, ?_, by omega⟩
    intro a b ha hb _
    exact (Nat.dvd_one.mp ha).trans (Nat.dvd_one.mp hb).symm

theorem exact_two_iff (n : Nat) (hn : 0<n) : Exact n 2 ↔ n=2 := by
  constructor
  · exact two_only hn
  · rintro rfl
    refine ⟨by decide, ?_, ?_⟩
    · intro a b ha hb hab
      rcases Nat.prime_two.eq_one_or_self_of_dvd a ha with rfl|rfl <;>
        rcases Nat.prime_two.eq_one_or_self_of_dvd b hb with rfl|rfl <;>
        simp_all [Nat.ModEq]
    · intro j hj hj2 hsep
      have hj1 : j=1 := by omega
      subst j
      have h := hsep 1 2 (by decide) (by decide) Nat.modEq_one
      omega

theorem infinite_prime_value {k : Nat} (hk : k.Prime) (hk2 : 2<k) :
    {n | Exact n k}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro bound
  obtain ⟨n,hn,_,he⟩ := prime_k_unbounded hk hk2 bound
  exact ⟨n,he,hn⟩

theorem infinite_six : {n | Exact n 6}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro bound
  obtain ⟨n,hn,he⟩ := six_unbounded bound
  exact ⟨n,he,hn⟩

#print axioms exact_one_iff
#print axioms exact_two_iff
#print axioms infinite_prime_value
#print axioms infinite_six


def intervalLCM : Nat → Nat
  | 0 => 1
  | n+1 => Nat.lcm (intervalLCM n) (n+1)

theorem intervalLCM_pos (n : Nat) : 0 < intervalLCM n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.lcm_pos ih (by omega)

theorem dvd_intervalLCM {d n : Nat} (hd : 0<d) (hn : d≤n) : d∣intervalLCM n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hs : d=n+1
    · subst d
      exact Nat.dvd_lcm_right _ _
    · exact dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

private theorem pow_not_dvd_intervalLCM {q e n : Nat} (hq : q.Prime) (he : 0<e)
    (hn : n<q^e) : ¬ q^e∣intervalLCM n := by
  induction n with
  | zero =>
    have hw : 1<q^e := by
      have hle : q^1≤q^e := Nat.pow_le_pow_right hq.pos (by omega)
      have hq2 := hq.two_le
      simpa using (show 1<q^1 from by simpa) |>.trans_le hle
    exact fun h => (not_le_of_gt hw) (Nat.le_of_dvd (by decide : 0<1) h)
  | succ n ih =>
    intro h
    have h1 := intervalLCM_pos n
    have h2 : 0<n+1 := by omega
    change q^e ∣ Nat.lcm (intervalLCM n) (n+1) at h
    have ht := (hq.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero (by omega) (by omega))).mp h
    rw [Nat.factorization_lcm (by omega : intervalLCM n≠0) (by omega : n+1≠0)] at ht
    change e≤max ((intervalLCM n).factorization q) ((n+1).factorization q) at ht
    rcases le_max_iff.mp ht with h|h
    · exact ih (by omega) ((hq.pow_dvd_iff_le_factorization (by omega : intervalLCM n≠0)).mpr h)
    · exact (not_le_of_gt hn)
        (Nat.le_of_dvd h2 ((hq.pow_dvd_iff_le_factorization (by omega : n+1≠0)).mpr h))

theorem prime_power_unbounded {q e : Nat} (hq : q.Prime) (he : 2≤e) (bound : Nat) :
    ∃ n>bound, n.Prime ∧ Exact n (q^e) := by
  let k := q^e
  have hq2 := hq.two_le
  have hqk : q<k := by
    have hle : q^2≤q^e := Nat.pow_le_pow_right hq.pos he
    have hgt : q<q^2 := by nlinarith
    exact hgt.trans_le hle
  let M := intervalLCM (k-1)
  have hM : 0<M := intervalLCM_pos _
  have hqM : q∣M := dvd_intervalLCM hq.pos (by omega)
  have hnot : ¬ k∣M := pow_not_dvd_intervalLCM hq (by omega) (by omega)
  have hM1 : (1+M) ≡ 1 [MOD M] := by
    change (1+M)%M=1%M
    simp
  have hC : (1+M).Coprime M := by
    change Nat.gcd (1+M) M=1
    rw [hM1.gcd_eq]
    simp
  have hqC : (1+M).Coprime q := by
    have hh := (hM1.of_dvd hqM).gcd_eq
    change Nat.gcd (1+M) q=1
    simpa using hh
  have hkC : (1+M).Coprime k := (Nat.coprime_pow_right_iff (by omega : 0<e) _ _).mpr hqC
  obtain ⟨p,hp,hpp,hpm⟩ := Nat.forall_exists_prime_gt_and_modEq bound
    (q:=M*k) (a:=1+M) (by positivity) (Nat.coprime_mul_iff_right.mpr ⟨hC,hkC⟩)
  have hpM := (hpm.of_dvd (dvd_mul_right M k)).trans hM1
  have hpk := hpm.of_dvd (dvd_mul_left k M)
  have hfail : ¬ (p ≡ 1 [MOD k]) := by
    intro hf
    have hh := hf.symm.trans hpk
    have hd := (Nat.modEq_iff_dvd' (by omega : 1≤1+M)).mp hh
    exact hnot (by simpa using hd)
  refine ⟨p,hp,hpp,by omega,?_,?_⟩
  · intro a b ha hb hx
    rcases hpp.eq_one_or_self_of_dvd a ha with rfl|rfl <;>
      rcases hpp.eq_one_or_self_of_dvd b hb with rfl|rfl
    · rfl
    · exact (hfail hx.symm).elim
    · exact (hfail hx).elim
    · rfl
  · intro j hj hjk hsep
    have hcol := hpM.of_dvd (dvd_intervalLCM hj (by omega) : j∣M)
    have hh := hsep p 1 dvd_rfl (one_dvd _) hcol
    have hp2 := hpp.two_le
    omega

#print axioms prime_power_unbounded


theorem total_positive {n : Nat} (hn : 0<n) : ∃ k, Exact n k := by
  classical
  have hExists : ∃ k, 0<k ∧ Separates n k := by
    refine ⟨n+1,by omega,?_⟩
    intro a b ha hb h
    have hal := Nat.le_of_dvd hn ha
    have hbl := Nat.le_of_dvd hn hb
    exact h.eq_of_lt_of_lt (by omega) (by omega)
  have h := Nat.find_spec hExists
  refine ⟨Nat.find hExists,h.1,h.2,?_⟩
  intro j hj hlt hsep
  exact (Nat.find_min hExists hlt) ⟨hj,hsep⟩

theorem infinite_prime_power {q e : Nat} (hq : q.Prime) (he : 2≤e) :
    {n | Exact n (q^e)}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro bound
  obtain ⟨n,hn,_,heq⟩ := prime_power_unbounded hq he bound
  exact ⟨n,heq,hn⟩

#print axioms total_positive
#print axioms infinite_prime_power

end A167234
namespace A167234
open scoped BigOperators

def avoidLCM (Q : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => if Q ∣ n+1 then avoidLCM Q n else Nat.lcm (avoidLCM Q n) (n+1)

theorem avoidLCM_pos (Q n : Nat) : 0 < avoidLCM Q n := by
  induction n with
  | zero => simp [avoidLCM]
  | succ n ih =>
    simp only [avoidLCM]
    split
    · exact ih
    · exact Nat.lcm_pos ih (by omega)

theorem dvd_avoidLCM {Q j n : Nat} (hj : 0<j) (hle : j≤n) (hn : ¬ Q∣j) :
    j∣avoidLCM Q n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [avoidLCM]
    by_cases hd : Q ∣ n+1
    · rw [if_pos hd]
      apply ih
      by_contra hh
      have e : j=n+1 := by omega
      exact hn (e ▸ hd)
    · rw [if_neg hd]
      by_cases he : j=n+1
      · subst j
        exact Nat.dvd_lcm_right _ _
      · exact dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

theorem pow_not_dvd_avoidLCM {q e : Nat} (hq : q.Prime) (he : 0<e) (n : Nat) :
    ¬ q^e∣avoidLCM (q^e) n := by
  induction n with
  | zero =>
    have hw : 1<q^e := by
      have hle : q^1≤q^e := Nat.pow_le_pow_right hq.pos (by omega)
      have hq2 := hq.two_le
      simpa using (show 1<q^1 from by simpa) |>.trans_le hle
    exact fun h => (not_le_of_gt hw) (Nat.le_of_dvd (by decide : 0<1) h)
  | succ n ih =>
    simp only [avoidLCM]
    split
    · exact ih
    · rename_i hnot
      intro hd
      have h1 := avoidLCM_pos (q^e) n
      have h2 : 0<n+1 := by omega
      have ht := (hq.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero (by omega) (by omega))).mp hd
      rw [Nat.factorization_lcm (by omega : avoidLCM (q^e) n≠0) (by omega : n+1≠0)] at ht
      change e ≤ max ((avoidLCM (q^e) n).factorization q) ((n+1).factorization q) at ht
      rcases le_max_iff.mp ht with h|h
      · exact ih ((hq.pow_dvd_iff_le_factorization (by omega : avoidLCM (q^e) n≠0)).mpr h)
      · exact hnot ((hq.pow_dvd_iff_le_factorization (by omega : n+1≠0)).mpr h)

theorem exists_isolating_prime {q e n : Nat} (hq : q.Prime) (he : 0<e)
    (h2 : q=2 → 2≤e) (hqN : 2≤e → q≤n) (b : Nat) :
    ∃ p>b, p.Prime ∧ p ≡ 1 [MOD avoidLCM (q^e) n] ∧
      ¬ p ≡ 1 [MOD q^e] ∧
      (5≤q^e → (¬ p ≡ 2 [MOD q^e]) ∧ (¬ (2*p) ≡ 1 [MOD q^e])) := by
  let M := avoidLCM (q^e) n
  have hM : 0<M := avoidLCM_pos _ _
  have hnot : ¬ q^e∣M := pow_not_dvd_avoidLCM hq he n
  have q2 := hq.two_le
  by_cases he1 : e=1
  · subst e
    simp only [pow_one] at M hnot ⊢
    have q3 : 2<q := by
      by_contra hc
      have e : q=2 := by omega
      exact (by omega : ¬ 2≤1) (h2 e)
    have hC : M.Coprime q := ((hq.coprime_iff_not_dvd).mpr hnot).symm
    let R := Nat.chineseRemainder hC 1 (q-1)
    have hRM : (R:Nat).Coprime M := by
      change Nat.gcd (R:Nat) M = 1
      rw [R.prop.1.gcd_eq]; simp
    have hRq : (R:Nat).Coprime q := by
      change Nat.gcd (R:Nat) q = 1
      rw [R.prop.2.gcd_eq]
      exact (Nat.coprime_of_lt_prime (n:=q-1) (by omega) (by omega) hq).symm
    obtain ⟨p,hp,hpp,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq b
      (q:=M*q) (a:=R) (by positivity) (Nat.coprime_mul_iff_right.mpr ⟨hRM,hRq⟩)
    have hpM := (hmod.of_dvd (dvd_mul_right M q)).trans R.prop.1
    have hpq := (hmod.of_dvd (dvd_mul_left q M)).trans R.prop.2
    refine ⟨p,hp,hpp,(by simpa only [M,pow_one] using hpM),?_,?_⟩
    · intro hf
      have he := (hpq.symm.trans hf).eq_of_lt_of_lt (by omega) (by omega)
      omega
    · intro h5
      constructor
      · intro hf
        have he := (hpq.symm.trans hf).eq_of_lt_of_lt (by omega) (by omega)
        omega
      · intro hf
        have hh := (hpq.mul_left 2).symm.trans hf
        have he : 2*(q-1)=q+(q-2) := by omega
        rw [he] at hh
        have hh' : q-2 ≡ 1 [MOD q] := (Nat.ModEq.add_left (q-2) (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q))).symm.trans (by simpa [Nat.add_comm] using hh)
        have hh'' := hh'.eq_of_lt_of_lt (by omega) (by omega)
        omega
  · have he2 : 2≤e := by omega
    have hqp : q∣q^e := by
      simpa using (pow_dvd_pow q (show 1≤e by omega))
    have hql : q<q^e := by
      have hle : q^2≤q^e := Nat.pow_le_pow_right hq.pos he2
      have hgt : q<q^2 := by nlinarith
      exact hgt.trans_le hle
    have hqM : q∣M := dvd_avoidLCM hq.pos (hqN he2) (by
      intro h; exact (not_le_of_gt hql) (Nat.le_of_dvd hq.pos h))
    have hM1 : (1+M) ≡ 1 [MOD M] := by
      change (1+M)%M=1%M
      simp
    have hC : (1+M).Coprime M := by
      change Nat.gcd (1+M) M=1
      rw [hM1.gcd_eq]; simp
    have hqC : (1+M).Coprime q := by
      have hh := (hM1.of_dvd hqM).gcd_eq
      change Nat.gcd (1+M) q=1
      simpa using hh
    have hkC : (1+M).Coprime (q^e) := (Nat.coprime_pow_right_iff he _ _).mpr hqC
    obtain ⟨p,hp,hpp,hpm⟩ := Nat.forall_exists_prime_gt_and_modEq b
      (q:=M*(q^e)) (a:=1+M) (by positivity) (Nat.coprime_mul_iff_right.mpr ⟨hC,hkC⟩)
    have hpM := (hpm.of_dvd (dvd_mul_right M (q^e))).trans hM1
    have hpk := hpm.of_dvd (dvd_mul_left (q^e) M)
    refine ⟨p,hp,hpp,hpM,?_,?_⟩
    · intro hf
      have hh := hf.symm.trans hpk
      have hd := (Nat.modEq_iff_dvd' (by omega : 1≤1+M)).mp hh
      exact hnot (by simpa using hd)
    · intro _
      have hPq := hpM.of_dvd hqM
      constructor
      · intro hh
        have hh' := hPq.symm.trans (hh.of_dvd hqp)
        have hD := (Nat.modEq_iff_dvd' (by decide : 1≤2)).mp hh'
        exact hq.not_dvd_one (by simpa using hD)
      · intro hh
        have hh' := (hPq.mul_left 2).symm.trans (hh.of_dvd hqp)
        have hD := (Nat.modEq_iff_dvd' (by decide : 1≤2)).mp hh'.symm
        exact hq.not_dvd_one (by simpa using hD)

end A167234

namespace A167234
open scoped BigOperators

private theorem split_prime_divisor {p a n : Nat} (hp : p.Prime) (ha : a∣p*n) :
    a∣n ∨ ∃ d, d∣n ∧ a=p*d := by
  obtain ⟨w,hw⟩ := ha
  have hpaw : p∣a*w := hw ▸ dvd_mul_right p n
  rcases hp.dvd_mul.mp hpaw with ⟨d,hd⟩|⟨v,hv⟩
  · apply Or.inr
    have he : p*n=p*(d*w) := by rw [hd] at hw; simpa [mul_assoc] using hw
    exact ⟨d,⟨w,Nat.eq_of_mul_eq_mul_left hp.pos he⟩,hd⟩
  · apply Or.inl
    have he : p*n=p*(a*v) := by rw [hv] at hw; simpa [mul_assoc,mul_comm,mul_left_comm] using hw
    exact ⟨v,Nat.eq_of_mul_eq_mul_left hp.pos he⟩

private theorem dvd_prod_prime_subsets (p : Nat → Nat) (S : Finset Nat)
    (hc : ∀ q∈S, (p q).Prime) {d : Nat} (hd : d∣∏ q∈S, p q) :
    ∃ T : Finset Nat, T⊆S ∧ d=∏ q∈T, p q := by
  classical
  induction S using Finset.induction_on generalizing d with
  | empty =>
    refine ⟨∅, by simp, ?_⟩
    simpa using Nat.dvd_one.mp (by simpa using hd)
  | @insert q S hq ih =>
    rw [Finset.prod_insert hq] at hd
    have hpr := hc q (Finset.mem_insert_self _ _)
    have hS : ∀ j∈S, (p j).Prime := fun j hj => hc j (Finset.mem_insert_of_mem hj)
    rcases split_prime_divisor hpr hd with h | ⟨d',hh,he⟩
    · obtain ⟨T,hT,hE⟩ := ih hS h
      exact ⟨T, fun t ht => Finset.mem_insert_of_mem (hT ht),hE⟩
    · obtain ⟨T,hT,hE⟩ := ih hS hh
      have hqT : q∉T := fun hm => hq (hT hm)
      refine ⟨insert q T,?_ ,?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl|ht
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hT ht)
      · rw [Finset.prod_insert hqT,he,hE]

private theorem prod_modEq_one (f : Nat → Nat) (S : Finset Nat) (Q : Nat)
    (h : ∀ q∈S, f q ≡ 1 [MOD Q]) : (∏ q∈S, f q) ≡ 1 [MOD Q] := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Nat.ModEq.refl 1
  | @insert q T hq ih =>
    rw [Finset.prod_insert hq]
    simpa using (h q (Finset.mem_insert_self _ _)).mul
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem prod_modEq_coord (f : Nat → Nat) (S : Finset Nat) (q Q : Nat)
    (h : ∀ j∈S, j≠q → f j ≡ 1 [MOD Q]) :
    (∏ j∈S, f j) ≡ (if q∈S then f q else 1) [MOD Q] := by
  classical
  by_cases hq : q∈S
  · rw [if_pos hq, ← Finset.mul_prod_erase _ _ hq]
    have hey := prod_modEq_one f (S.erase q) Q (fun j hj => h j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
    simpa using (Nat.ModEq.refl (f q)).mul hey
  · rw [if_neg hq]
    exact prod_modEq_one f S Q (fun j hj => by
      have hne : j≠q := fun he => hq (he ▸ hj)
      exact h j hj hne)

private theorem missing_coord {u j : Nat} (hu : u≠0) (hj : j≠0) (h : ¬u∣j) :
    ∃ q∈u.primeFactors, ¬ q^(u.factorization q)∣j := by
  by_contra hn
  push Not at hn
  apply h
  apply (Nat.factorization_prime_le_iff_dvd hu hj).mp
  intro q hq
  by_cases hm : q∈u.primeFactors
  · exact (hq.pow_dvd_iff_le_factorization hj).mp (hn q hm)
  · have hz : u.factorization q=0 := by
      exact Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hm)
    simp [hz]

def coordPow (u q : Nat) := q^(u.factorization q)

private theorem coord_dvd {u q : Nat} (hu : u≠0) (hq : q∈u.primeFactors) :
    coordPow u q ∣ u :=
  (Nat.prime_of_mem_primeFactors hq).pow_dvd_iff_le_factorization hu |>.mpr le_rfl

private theorem strict_coord {u q r : Nat} (hu : 0<u)
    (hq : q∈u.primeFactors) (hr : r∈u.primeFactors) (hne : q≠r) :
    coordPow u q < u := by
  have hd := coord_dvd (by omega : u≠0) hq
  have hle := Nat.le_of_dvd hu hd
  by_contra h
  have he : coordPow u q=u := by omega
  have hd' := Nat.dvd_of_mem_primeFactors hr
  rw [← he] at hd'
  change r∣q^(u.factorization q) at hd'
  have hh := (Nat.prime_of_mem_primeFactors hr).dvd_of_dvd_pow hd'
  exact hne ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hr)
    (Nat.prime_of_mem_primeFactors hq)).mp hh).symm

private theorem other_coord_not_dvd {u q r : Nat} (hq : q∈u.primeFactors) (hr : r∈u.primeFactors)
    (hne : q≠r) : ¬coordPow u q∣coordPow u r := by
  intro hd
  have qp := Nat.prime_of_mem_primeFactors hq
  have rp := Nat.prime_of_mem_primeFactors hr
  have he := qp.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hq).2.2
    (Nat.dvd_of_mem_primeFactors hq)
  have ha : q∣coordPow u q := by
    unfold coordPow
    simpa using (pow_dvd_pow q (show 1≤u.factorization q by omega))
  exact hne ((Nat.prime_dvd_prime_iff_eq qp rp).mp (qp.dvd_of_dvd_pow (dvd_trans ha hd)))

private theorem exists_coords {u k : Nat} (hu : 1<u) (huk : u≤k)
    (h2 : 2∈u.primeFactors → 2≤u.factorization 2) (b : Nat) :
    ∃ f : Nat → Nat,
    (∀ q∈u.primeFactors, b<f q ∧ (f q).Prime ∧
      f q ≡ 1 [MOD avoidLCM (coordPow u q) (k-1)] ∧
      (¬ f q ≡ 1 [MOD coordPow u q]) ∧
      (5≤coordPow u q → (¬ f q ≡ 2 [MOD coordPow u q]) ∧
        (¬ (2*f q) ≡ 1 [MOD coordPow u q]))) := by
  classical
  have h : ∀ q, ∃ p, q∈u.primeFactors → b<p ∧ p.Prime ∧
      p ≡ 1 [MOD avoidLCM (coordPow u q) (k-1)] ∧
      (¬ p ≡ 1 [MOD coordPow u q]) ∧
      (5≤coordPow u q → (¬ p ≡ 2 [MOD coordPow u q]) ∧
        (¬ (2*p) ≡ 1 [MOD coordPow u q])) := by
    intro q
    by_cases hq : q∈u.primeFactors
    · have qp := Nat.prime_of_mem_primeFactors hq
      have he := qp.factorization_pos_of_dvd (by omega : u≠0) (Nat.dvd_of_mem_primeFactors hq)
      have hh2 : q=2 → 2≤u.factorization q := fun ht => by subst q; exact h2 hq
      have hN : 2≤u.factorization q → q≤k-1 := by
        intro he2
        have hle : q^2≤coordPow u q := Nat.pow_le_pow_right qp.pos he2
        have hle' : coordPow u q≤u := Nat.le_of_dvd (by omega) (coord_dvd (by omega) hq)
        have hlt : q<q^2 := by have := qp.two_le; nlinarith
        omega
      obtain ⟨p,hp,hpr,hM,hN,hR⟩ := exists_isolating_prime qp he hh2 hN b
      exact ⟨p,fun _ => ⟨hp,hpr,hM,hN,hR⟩⟩
    · exact ⟨1,fun hc => (hq hc).elim⟩
  choose f hf using h
  exact ⟨f, fun q hq => hf q hq⟩

private theorem coord_product_residue {u k : Nat} (hu : 0<u) (huk : u≤k) (f : Nat → Nat)
    (hf : ∀ j∈u.primeFactors, f j ≡ 1 [MOD avoidLCM (coordPow u j) (k-1)])
    {S : Finset Nat} (hS : S⊆u.primeFactors) {q : Nat} (hq : q∈u.primeFactors) :
    (∏ j∈S, f j) ≡ (if q∈S then f q else 1) [MOD coordPow u q] := by
  apply prod_modEq_coord
  intro j hj hnej
  have hj' := hS hj
  have hpos : 0<coordPow u q := pow_pos (Nat.pos_of_mem_primeFactors hq) _
  have hh := strict_coord hu hq hj' hnej.symm
  exact (hf j hj').of_dvd (dvd_avoidLCM hpos (by omega) (other_coord_not_dvd hj' hq hnej))

private theorem prod_coords_separates {u k : Nat} (hu : 0<u) (huk : u≤k) (f : Nat → Nat)
    (hpr : ∀ q∈u.primeFactors, (f q).Prime)
    (hf : ∀ j∈u.primeFactors, f j ≡ 1 [MOD avoidLCM (coordPow u j) (k-1)])
    (hn : ∀ j∈u.primeFactors, ¬ f j ≡ 1 [MOD coordPow u j]) :
    Separates (∏ q∈u.primeFactors, f q) u := by
  classical
  intro a b ha hb he
  obtain ⟨S,hS,ea⟩ := dvd_prod_prime_subsets f u.primeFactors hpr ha
  obtain ⟨T,hT,eb⟩ := dvd_prod_prime_subsets f u.primeFactors hpr hb
  have hl : ∀ q∈u.primeFactors, q∈S ↔ q∈T := by
    intro q hq
    have hA := coord_product_residue hu huk f hf hS hq
    have hB := coord_product_residue hu huk f hf hT hq
    rw [← ea] at hA
    rw [← eb] at hB
    have hh := hA.symm.trans ((he.of_dvd (coord_dvd (by omega) hq)).trans hB)
    by_cases qS : q∈S
    · by_cases qT : q∈T
      · simp [qS,qT]
      · rw [if_pos qS,if_neg qT] at hh
        exact (hn q hq hh).elim
    · by_cases qT : q∈T
      · rw [if_neg qS,if_pos qT] at hh
        exact (hn q hq hh.symm).elim
      · simp [qS,qT]
  have hST : S=T := by
    ext q
    by_cases hq : q∈u.primeFactors
    · exact hl q hq
    · exact iff_of_false (fun hh => hq (hS hh)) (fun hh => hq (hT hh))
  rw [ea,eb,hST]

theorem coordinate_composite_unbounded {k : Nat} (hk : 1<k)
    (h2 : 2∈k.primeFactors → 2≤k.factorization 2) (b : Nat) :
    ∃ n>b, Exact n k := by
  obtain ⟨f,hf⟩ := exists_coords hk le_rfl h2 (b+1)
  let n := ∏ q∈k.primeFactors, f q
  obtain ⟨q,hq,_⟩ := missing_coord (by omega : k≠0) (by decide : (1:Nat)≠0)
    (by intro h; have := Nat.le_of_dvd (by decide : 0<1) h; omega)
  have hqn : f q∣n := by
    classical
    change f q ∣ ∏ j∈k.primeFactors, f j
    rw [← Finset.mul_prod_erase _ _ hq]
    exact dvd_mul_right _ _
  have hnpos : 0<n := by
    apply Finset.prod_pos
    intro j hj
    exact (hf j hj).2.1.pos
  have hb := (hf q hq).1
  have hn := Nat.le_of_dvd hnpos hqn
  refine ⟨n,by omega,by omega,?_,?_⟩
  · exact prod_coords_separates (by omega) le_rfl f (fun q hq => (hf q hq).2.1)
      (fun q hq => (hf q hq).2.2.1) (fun q hq => (hf q hq).2.2.2.1)
  · intro j hj hjk hs
    have hnd : ¬k∣j := fun hh => (not_le_of_gt hjk) (Nat.le_of_dvd hj hh)
    obtain ⟨r,hr,hrj⟩ := missing_coord (by omega : k≠0) (by omega : j≠0) hnd
    have hm := dvd_avoidLCM hj (by omega : j≤k-1) hrj
    have hfr : f r∣n := by
      classical
      change f r ∣ ∏ j∈k.primeFactors, f j
      rw [← Finset.mul_prod_erase _ _ hr]
      exact dvd_mul_right _ _
    have h := hs (f r) 1 hfr (one_dvd _) (((hf r hr).2.2.1).of_dvd hm)
    have h2 := (hf r hr).2.1.two_le
    omega

#print axioms coordinate_composite_unbounded
end A167234

namespace A167234
open scoped BigOperators

private theorem exists_large_coord {u : Nat} (hu : 3<u) (huo : ¬2∣u) :
    ∃ q∈u.primeFactors, 5≤coordPow u q := by
  by_contra hno
  push Not at hno
  have hU : u∣3 := by
    apply (Nat.factorization_prime_le_iff_dvd (by omega : u≠0) (by decide : (3:Nat)≠0)).mp
    intro q hq
    by_cases hm : q∈u.primeFactors
    · have hqU := Nat.dvd_of_mem_primeFactors hm
      have hq2 := hq.two_le
      have hne : q≠2 := fun he => huo (he ▸ hqU)
      have he := hq.factorization_pos_of_dvd (by omega : u≠0) hqU
      have hl : q≤coordPow u q := by
        have he' : q^1≤q^(u.factorization q) := Nat.pow_le_pow_right hq.pos (by omega)
        simpa [coordPow] using he'
      have hc := hno q hm
      have hqq : q=3 := by
        have h4 : ¬ (4:Nat).Prime := by decide
        by_contra h
        have heq : q=4 := by omega
        exact h4 (heq ▸ hq)
      subst q
      have hv : u.factorization 3≤1 := by
        by_contra hh
        have heq : 3^2≤coordPow u 3 := Nat.pow_le_pow_right (by decide) (by omega)
        norm_num at heq
        omega
      have hh : (3:Nat).factorization 3 = 1 := by simp [Nat.prime_three.factorization_self]
      simpa [hh] using hv
    · have hn : u.factorization q=0 :=
        Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hm)
      simp [hn]
  have hle := Nat.le_of_dvd (by decide : 0<3) hU
  omega

private theorem separate_twice_odd {N u : Nat} (huo : ¬ 2∣N) (hs : Separates N u) :
    Separates (2*N) (2*u) := by
  intro a b ha hb he
  have he2 : a ≡ b [MOD 2] := he.of_dvd (dvd_mul_right 2 u)
  have heu : a ≡ b [MOD u] := he.of_dvd (dvd_mul_left u 2)
  rcases split_prime_divisor Nat.prime_two ha with ha' | ⟨a',ha',ea⟩ <;>
    rcases split_prime_divisor Nat.prime_two hb with hb' | ⟨b',hb',eb⟩
  · exact hs a b ha' hb' heu
  · have hnot : ¬2∣a := fun h => huo (dvd_trans h ha')
    have hyes : 2∣b := ⟨b',eb⟩
    exact (hnot ((he2.dvd_iff (dvd_refl 2)).mpr hyes)).elim
  · have hnot : ¬2∣b := fun h => huo (dvd_trans h hb')
    have hyes : 2∣a := ⟨a',ea⟩
    exact (hnot ((he2.dvd_iff (dvd_refl 2)).mp hyes)).elim
  · rw [ea,eb] at he ⊢
    exact congrArg (2*·) (hs a' b' ha' hb' (Nat.ModEq.mul_left_cancel' (by decide : (2:Nat)≠0) he))

theorem coordinate_twice_odd_unbounded {u : Nat} (hu : 3<u) (huo : ¬ 2∣u) (b : Nat) :
    ∃ n>b, Exact n (2*u) := by
  classical
  have huk : u≤2*u := by omega
  have h2 : 2∈u.primeFactors → 2≤u.factorization 2 :=
    fun hm => (huo (Nat.dvd_of_mem_primeFactors hm)).elim
  obtain ⟨f,hf⟩ := exists_coords (by omega : 1<u) huk h2 (b+2*u+3)
  let N := ∏ q∈u.primeFactors, f q
  have hpN : 0<N := by
    apply Finset.prod_pos
    intro i hi
    exact (hf i hi).2.1.pos
  have hcf (q : Nat) (hq : q∈u.primeFactors) : u.Coprime (f q) :=
    (Nat.coprime_of_lt_prime (n:=u) (by omega) (by have := (hf q hq).1; omega) (hf q hq).2.1).symm
  have ho (q : Nat) (hq : q∈u.primeFactors) : ¬2∣f q := by
    intro hh
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hf q hq).2.1).mp hh
    have hbig := (hf q hq).1
    omega
  have hoN : ¬2∣N := by
    have ht : ∀ S : Finset Nat, S⊆u.primeFactors → ¬2∣∏ q∈S, f q := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert q T hq ih =>
        intro hs hh
        rw [Finset.prod_insert hq] at hh
        rcases Nat.prime_two.dvd_mul.mp hh with hh|hh
        · exact ho q (hs (Finset.mem_insert_self _ _)) hh
        · exact ih (fun j hj => hs (Finset.mem_insert_of_mem hj)) hh
    exact ht _ (fun _ h => h)
  have hNsep : Separates N u :=
    prod_coords_separates (by omega) huk f (fun q hq => (hf q hq).2.1)
      (fun q hq => (hf q hq).2.2.1) (fun q hq => (hf q hq).2.2.2.1)
  have hU2 : (2:Nat).Coprime u := ((Nat.prime_two.coprime_iff_not_dvd).mpr huo)
  let R := Nat.chineseRemainder hU2 1 2
  have hR2 : (R:Nat).Coprime 2 := by
    change Nat.gcd (R:Nat) 2 = 1
    rw [R.prop.1.gcd_eq]; simp
  have hRu : (R:Nat).Coprime u := by
    change Nat.gcd (R:Nat) u=1
    rw [R.prop.2.gcd_eq]
    exact hU2
  obtain ⟨p,hpb,hp,hpmod⟩ := Nat.forall_exists_prime_gt_and_modEq (b+2*u)
    (q:=2*u) (a:=R) (by positivity) (Nat.coprime_mul_iff_right.mpr ⟨hR2,hRu⟩)
  have hp2 := (hpmod.of_dvd (dvd_mul_right 2 u)).trans R.prop.1
  have hpu := (hpmod.of_dvd (dvd_mul_left u 2)).trans R.prop.2
  have hcp : u.Coprime p := (Nat.coprime_of_lt_prime (n:=u) (by omega) (by omega) hp).symm
  have hCross : ∀ a d, a∣N → d∣N → ¬ a ≡ p*d [MOD u] := by
    intro a d ha hd hh
    obtain ⟨q,hq,hQ⟩ := exists_large_coord hu huo
    obtain ⟨S,hS,ea⟩ := dvd_prod_prime_subsets f u.primeFactors (fun j hj => (hf j hj).2.1) ha
    obtain ⟨T,hT,ed⟩ := dvd_prod_prime_subsets f u.primeFactors (fun j hj => (hf j hj).2.1) hd
    have ha' := coord_product_residue (by omega : 0<u) huk f
      (fun j hj => (hf j hj).2.2.1) hS hq
    have hd' := coord_product_residue (by omega : 0<u) huk f
      (fun j hj => (hf j hj).2.2.1) hT hq
    rw [← ea] at ha'
    rw [← ed] at hd'
    have hdiv := coord_dvd (by omega : u≠0) hq
    have hpQ := hpu.of_dvd hdiv
    have hEq := ha'.symm.trans ((hh.of_dvd hdiv).trans (hpQ.mul hd'))
    have hopt := (hf q hq).2.2.2.2 hQ
    by_cases hx : q∈S <;> by_cases hy : q∈T <;> simp only [hx,hy,if_pos,if_neg,not_false_eq_true,Nat.mul_one] at hEq
    · have hQp : (coordPow u q).Coprime (f q) := by
        have hle := Nat.le_of_dvd (by omega : 0<u) hdiv
        have hbig := (hf q hq).1
        exact (Nat.coprime_of_lt_prime (n:=coordPow u q) (by omega) (by omega) (hf q hq).2.1).symm
      have hh' : 1*f q ≡ 2*f q [MOD coordPow u q] := by simpa using hEq
      have hcon := Nat.ModEq.cancel_right_of_coprime hQp hh'
      have heq := hcon.eq_of_lt_of_lt (by omega) (by omega)
      omega
    · exact hopt.1 hEq
    · exact hopt.2 hEq.symm
    · have heq := hEq.eq_of_lt_of_lt (by omega) (by omega)
      omega
  have hsPN : Separates (p*N) u := by
    intro a d ha hd he
    rcases split_prime_divisor hp ha with ha' | ⟨a',ha',ea⟩ <;>
      rcases split_prime_divisor hp hd with hd' | ⟨d',hd',ed⟩
    · exact hNsep a d ha' hd' he
    · exact (hCross a d' ha' hd' (by simpa [ed] using he)).elim
    · exact (hCross d a' hd' ha' (by simpa [ea] using he.symm)).elim
    · rw [ea,ed] at he ⊢
      exact congrArg (p*·) (hNsep a' d' ha' hd' (Nat.ModEq.cancel_left_of_coprime hcp he))
  have hPNodd : ¬2∣p*N := by
    intro hh
    rcases Nat.prime_two.dvd_mul.mp hh with hh|hh
    · have h := (hp2.dvd_iff (dvd_refl 2)).mp hh
      exact Nat.prime_two.not_dvd_one h
    · exact hoN hh
  let n := 2*(p*N)
  have hnpos : 0<n := Nat.mul_pos (by decide) (Nat.mul_pos hp.pos hpN)
  have hpN : p∣n := dvd_trans (dvd_mul_right p N) (dvd_mul_left (p*N) 2)
  have hple := Nat.le_of_dvd hnpos hpN
  refine ⟨n,by omega,by omega,separate_twice_odd hPNodd hsPN,?_⟩
  intro j hj hju hs
  by_cases hU : u∣j
  · obtain ⟨w,hw⟩ := hU
    have w1 : w=1 := by
      by_cases h0 : w=0
      · simp [h0] at hw; omega
      · by_contra h1
        have hh : u*2≤u*w := Nat.mul_le_mul_left u (by omega)
        omega
    have hje : j=u := by simpa [w1] using hw
    rw [hje] at hs
    have he := hs p 2 hpN (dvd_mul_right _ _) hpu
    omega
  · obtain ⟨q,hq,hbad⟩ := missing_coord (by omega : u≠0) (by omega : j≠0) hU
    have hm := dvd_avoidLCM hj (by omega : j≤2*u-1) hbad
    have hqd : f q∣N := by
      change f q ∣ ∏ j∈u.primeFactors, f j
      rw [← Finset.mul_prod_erase _ _ hq]
      exact dvd_mul_right _ _
    have hqn : f q∣n := dvd_trans hqd (dvd_trans (dvd_mul_left N p) (dvd_mul_left (p*N) 2))
    have he := hs (f q) 1 hqn (one_dvd _) (((hf q hq).2.2.1).of_dvd hm)
    have h2 := (hf q hq).2.1.two_le
    omega

theorem arbitrary_value_unbounded {k : Nat} (hk : 2<k) (b : Nat) :
    ∃ n>b, Exact n k := by
  by_cases h : 2∈k.primeFactors → 2≤k.factorization 2
  · exact coordinate_composite_unbounded (by omega) h b
  · push Not at h
    obtain ⟨hmem,hv⟩ := h
    have hdk := Nat.dvd_of_mem_primeFactors hmem
    obtain ⟨u,hu⟩ := hdk
    have huo : ¬2∣u := by
      rintro ⟨w,hw⟩
      have hD : 2^2∣k := ⟨w,by rw [hu,hw]; ring⟩
      have hC := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : k≠0)).mp hD
      omega
    by_cases hu3 : u=3
    · simpa [hu,hu3] using six_unbounded b
    · have hgt : 3<u := by
        by_contra hh
        have hu2 : u=2 := by omega
        exact huo (by rw [hu2])
      rw [hu]
      exact coordinate_twice_odd_unbounded hgt huo b

/-- The minimum divisor-separating modulus of OEIS A167234 takes every value k>2
infinitely often. -/
theorem infinite_exact {k : Nat} (hk : 2<k) : {n | Exact n k}.Infinite :=
  Set.infinite_iff_exists_gt.mpr fun b => by
    obtain ⟨n,hn,he⟩ := arbitrary_value_unbounded hk b
    exact ⟨n,he,hn⟩

#print axioms coordinate_twice_odd_unbounded
#print axioms arbitrary_value_unbounded
#print axioms infinite_exact

end A167234

namespace A167234

theorem exact_unique {n a b : Nat} (ha : Exact n a) (hb : Exact n b) : a=b := by
  rcases lt_trichotomy a b with h|h|h
  · exact (hb.2.2 a ha.1 h ha.2.1).elim
  · exact h
  · exact (ha.2.2 b hb.1 h hb.2.1).elim

theorem positive_of_exact {n k : Nat} (h : Exact n k) : 0<n := by
  by_contra hn
  have he : n=0 := by omega
  subst n
  have hc : k ≡ 0 [MOD k] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  have hzero := h.2.1 k 0 (dvd_zero _) (dvd_zero _) hc
  have hk := h.1
  omega

theorem separates_positive_divisors (n k : Nat) (hn : 0<n) :
    Separates n k ↔ Set.InjOn (fun d : Nat => d%k) {d | 0<d ∧ d∣n} := by
  constructor
  · intro hs a ha b hb h
    exact hs a b ha.2 hb.2 h
  · intro hs a b ha hb h
    have hap : 0<a := by
      by_contra hp
      have hz : a=0 := by omega
      subst a
      simp at ha
      omega
    have hbp : 0<b := by
      by_contra hp
      have hz : b=0 := by omega
      subst b
      simp at hb
      omega
    exact hs ⟨hap,ha⟩ ⟨hbp,hb⟩ h

/-- OEIS A167234 on positive input, extended at zero by the convention value(0)=0. -/
noncomputable def value (n : Nat) : Nat := by
  classical
  exact if h : 0<n then Nat.find (total_positive h) else 0

theorem value_exact {n : Nat} (h : 0<n) : Exact n (value n) := by
  classical
  simpa only [value, dif_pos h] using Nat.find_spec (total_positive h)

theorem value_eq_iff_exact {n k : Nat} (hk : 0<k) : value n = k ↔ Exact n k := by
  constructor
  · intro h
    by_cases hn : 0<n
    · rw [← h]
      exact value_exact hn
    · simp [value,hn] at h
      omega
  · intro h
    exact exact_unique (value_exact (positive_of_exact h)) h

theorem value_one_iff (n : Nat) : value n=1 ↔ n=1 :=
  (value_eq_iff_exact (by decide)).trans (exact_one_iff n)

theorem value_two_iff (n : Nat) : value n=2 ↔ n=2 := by
  by_cases hn : n=0
  · simp [value,hn]
  · exact (value_eq_iff_exact (by decide)).trans (exact_two_iff n (by omega))

theorem infinite_values {k : Nat} (hk : 2<k) : {n | value n=k}.Infinite := by
  have he : {n | value n=k} = {n | Exact n k} := by
    ext n
    exact value_eq_iff_exact (by omega)
  rw [he]
  exact infinite_exact hk

#print axioms separates_positive_divisors
#print axioms value_one_iff
#print axioms value_two_iff
#print axioms infinite_values

end A167234

