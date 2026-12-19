import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.Ring.Basic

/-!
Full formal verification of Antti Karttunen's A166102 = 3·A166103 conjecture.

The multiplier argument bounding the reduced denominator by 3 also appears in the earlier
A166272 proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a166272.lean .
The composite classification, CRT sum and exact increasing termwise bridge are provided below.
The sequence functions have index zero for the first OEIS term.
-/
namespace A166102

open Finset

def positives (m : Nat) : Finset Nat := (Icc 1 (m-1)).filter (fun n => jacobiSym n m=1)
def positiveSum (m : Nat) : Nat := (positives m).sum id

theorem mem_pos {m x : Nat} (h : x∈positives m) : 1≤x ∧ x<m ∧ jacobiSym x m=1 := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp h
  obtain ⟨h₃,h₄⟩ := Finset.mem_Icc.mp h₁
  exact ⟨h₃,by omega,h₂⟩

theorem stable (m u : Nat) (hm : 1<m) (hu : jacobiSym u m=1) :
    Set.MapsTo (fun x : Nat => (u*x)%m) (positives m) (positives m) := by
  intro x hx
  change (u*x)%m ∈ positives m
  have hxj := (mem_pos hx).2.2
  have hp : jacobiSym ((u*x)%m : Nat) m=1 := by
    rw [Int.natCast_mod,← jacobiSym.mod_left,Nat.cast_mul,jacobiSym.mul_left,hu,hxj,one_mul]
  have hpos : 1≤(u*x)%m := by
    by_contra h
    have he : (u*x)%m=0 := by omega
    rw [he,Nat.cast_zero,jacobiSym.zero_left hm] at hp
    omega
  have hb := Nat.mod_lt (u*x) (by omega : 0<m)
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos,by omega⟩,hp⟩

theorem mul_sum_fixed (m u : Nat) (hm : 1<m) (hc : Nat.Coprime u m) (hu : jacobiSym u m=1) :
    (u : ZMod m)*(positiveSum m : ZMod m) = (positiveSum m : ZMod m) := by
  let f := fun x : Nat => (u*x)%m
  have hstab := stable m u hm hu
  have hinj : Set.InjOn f (positives m) := by
    intro a ha b hb h
    exact (Nat.ModEq.cancel_left_of_coprime hc.symm h).eq_of_lt_of_lt
      (mem_pos ha).2.1 (mem_pos hb).2.1
  have hsur := Finset.surjOn_of_injOn_of_card_le f hstab hinj le_rfl
  have H : (∑ x∈positives m, ((f x : Nat):ZMod m)) = ∑ x∈positives m, (x:ZMod m) :=
    Finset.sum_nbij f hstab hinj hsur (by simp)
  unfold positiveSum
  push_cast
  rw [Finset.mul_sum]
  exact Eq.trans (Finset.sum_congr rfl (by
    intro x hx
    dsimp only [f]
    rw [ZMod.natCast_mod,Nat.cast_mul]
    rfl)) H

theorem ann (m u : Nat) (hm : 1<m) (hu1 : 0<u) (hc : Nat.Coprime u m)
    (hu : jacobiSym u m=1) : m∣(u-1)*positiveSum m := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast [show 1≤u by omega]
  rw [sub_mul,one_mul,mul_sum_fixed m u hm hc hu,sub_self]

theorem three_ann (m : Nat) (hm : 1<m) (ho : Odd m) : m∣3*positiveSum m := by
  have hc : Nat.Coprime 4 m := by
    simpa using ho.coprime_two_right.symm.pow_left 2
  exact ann m 4 hm (by decide) hc (jacobiSym.at_four ho)

theorem integral_if_unit (m u : Nat) (hm : 1<m) (ho : Odd m) (hc : Nat.Coprime u m)
    (hJ : jacobiSym u m=1) (hmod : u%3≠1) (hu : 0<u) :
    m∣positiveSum m := by
  have h := Nat.dvd_gcd (three_ann m hm ho) (ann m u hm hu hc hJ)
  have hco : Nat.Coprime 3 (u-1) := (Nat.prime_three.coprime_iff_not_dvd).2 (by
    intro hh
    have H := Nat.mod_eq_zero_of_dvd hh
    omega)
  rw [Nat.gcd_mul_right,hco.gcd_eq_one,Nat.one_mul] at h
  exact h

theorem integral_if_coprime_three (m : Nat) (hm : 1<m) (ho : Odd m) (hc : Nat.Coprime m 3) :
    m∣positiveSum m :=
  hc.dvd_of_dvd_mul_left (three_ann m hm ho)

#print axioms A166102.three_ann
#print axioms A166102.integral_if_unit



theorem jacobi_three_odd (n t : Nat) :
    jacobiSym n (3^(2*t+1))=1 ↔ n%3=1 := by
  rw [jacobiSym.pow_right]
  have H : jacobiSym n 3=jacobiSym (n%3 :Nat) 3 := by
    rw [Int.natCast_mod,← jacobiSym.mod_left]
  rw [H]
  have hn : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases hn with hn|hn|hn
  · rw [hn,Nat.cast_zero,jacobiSym.zero_left (by decide),zero_pow (by omega)]
    simp
  · simp [hn]
  · rw [hn]
    have he : jacobiSym 2 3 = -1 := by norm_num
    rw [Nat.cast_ofNat,he,pow_succ,pow_mul]
    norm_num

theorem two_sum_linear (N : Nat) :
    2 * (∑ j∈range N, (3*j+1)) + N = 3*N*N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    rw [Nat.mul_add]
    have he : 3*(N+1)*(N+1) = 3*N*N + 6*N+3 := by ring
    change 2 * (∑ j∈range N, (3*j+1)) + 2*(3*N+1) + (N+1) = 3*(N+1)*(N+1)
    rw [he]
    omega

theorem odd_three_power_sum (t : Nat) :
    2*positiveSum (3^(2*t+1)) + 3^(2*t) = 3*(3^(2*t))*(3^(2*t)) := by
  let N := 3^(2*t)
  let k := 3^(2*t+1)
  let f := fun j : Nat => 3*j+1
  have hk : k=3*N := by dsimp [k,N]; rw [pow_succ]; omega
  have hjac (n : Nat) : jacobiSym n k=1 ↔ n%3=1 := jacobi_three_odd n t
  have Hmap : Set.MapsTo f (range N) (positives k) := by
    intro j hj
    have hbound := Finset.mem_range.mp hj
    change 3*j+1 ∈ positives k
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,(hjac _).mpr (by omega)⟩
  have Hinj : Set.InjOn f (range N) := by
    intro a ha b hb H
    change 3*a+1=3*b+1 at H
    omega
  have Hsur : Set.SurjOn f (range N) (positives k) := by
    intro n hn
    obtain ⟨h₀,h₁,h₂⟩ := mem_pos hn
    have hs := (hjac n).mp h₂
    exact ⟨n/3,Finset.mem_range.mpr (by omega),by change 3*(n/3)+1=n; omega⟩
  have he : (∑ j∈range N, f j) = positiveSum k := Finset.sum_nbij f Hmap Hinj Hsur (by simp)
  change 2*positiveSum k+N=3*N*N
  rw [← he]
  exact two_sum_linear N

theorem nonintegral_odd_three_power (t : Nat) :
    ¬(3^(2*t+1) ∣ positiveSum (3^(2*t+1))) := by
  let N := 3^(2*t)
  let k := 3^(2*t+1)
  have hk : k=3*N := by dsimp [k,N]; rw [pow_succ]; omega
  have hpos : 0<N := Nat.pow_pos (by decide)
  have hh : 2*positiveSum k+N=3*N*N := odd_three_power_sum t
  intro h
  change k∣positiveSum k at h
  have h₁ : k∣3*N*N := hk.symm ▸ Nat.dvd_mul_right (3*N) N
  have h₂ : k∣2*positiveSum k := Nat.dvd_mul_left_of_dvd h 2
  rw [← hh] at h₁
  have h₃ := Nat.dvd_sub h₁ h₂
  have he : 2*positiveSum k+N - 2*positiveSum k=N := by omega
  rw [he] at h₃
  exact (show ¬k≤N by omega) (Nat.le_of_dvd hpos h₃)

#print axioms A166102.nonintegral_odd_three_power



theorem jacobi_congr {u a m : Nat} (h : u ≡ a [MOD m]) : jacobiSym u m=jacobiSym a m := by
  apply jacobiSym.mod_left'
  rw [← Int.natCast_mod,← Int.natCast_mod]
  exact congrArg Nat.cast h

theorem integral_crt (e v t : Nat) (he : 0<e) (ho : Odd v)
    (hc : Nat.Coprime 3 v) (ht : jacobiSym t v=(-1:Int)^e) :
    3^e*v ∣ positiveSum (3^e*v) := by
  let m := 3^e*v
  have hpr : 3≤3^e := by simpa using Nat.pow_le_pow_right (n:=3) (by decide) (show 1≤e by omega)
  have hov : 0<v := ho.pos
  have hm : 1<m := by
    have hh := Nat.le_mul_of_pos_right (3^e) hov
    change 1<3^e*v
    omega
  have hmo : Odd m := ((show Odd (3:Nat) by decide).pow).mul ho
  obtain ⟨u,hu3,huv⟩ := Nat.chineseRemainder (hc.pow_left e) 2 t
  have hum : u%3=2 := hu3.of_dvd (by simpa using Nat.pow_dvd_pow 3 (show 1≤e by omega))
  have hju : jacobiSym u 3 = -1 := by
    rw [jacobi_congr (show u ≡ 2 [MOD 3] from hum)]
    norm_num
  have hJ : jacobiSym u m=1 := by
    change jacobiSym u (3^e*v)=1
    rw [jacobiSym.mul_right' _ (pow_ne_zero _ (by decide)) (by omega),jacobiSym.pow_right,
        hju,jacobi_congr huv,ht,← mul_pow]
    norm_num
  let _ : NeZero m := ⟨by omega⟩
  have hcU : Nat.Coprime u m := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra h
    have he := jacobiSym.eq_zero_iff_not_coprime.mpr (by
      rw [Int.gcd_natCast_natCast]
      exact h)
    omega
  exact integral_if_unit m u hm hmo hcU hJ (by omega) (by
    by_contra hz
    have hh : u=0 := by omega
    rw [hh] at hum
    omega)

theorem integral_even_three_exponent (e v : Nat) (he : 0<e) (hev : Even e)
    (ho : Odd v) (hc : Nat.Coprime 3 v) :
    3^e*v ∣ positiveSum (3^e*v) := by
  apply integral_crt e v 1 he ho hc
  rw [Nat.cast_one,jacobiSym.one_left]
  obtain ⟨d,hd⟩ := hev
  rw [hd,pow_add]
  rw [← mul_pow]
  norm_num

#print axioms A166102.integral_crt
#print axioms A166102.integral_even_three_exponent



theorem odd_prime_power_iff (p e : Nat) (hp : p.Prime) (hpo : Odd p) :
    (¬ p^e∣positiveSum (p^e)) ↔ (p=3 ∧ Odd e) := by
  by_cases hp3 : p=3
  · subst p
    by_cases he : Odd e
    · obtain ⟨t,ht⟩ := he
      rw [ht]
      simp only [true_and]
      constructor
      · intro _
        exact ⟨t,rfl⟩
      · intro _
        exact nonintegral_odd_three_power t
    · have hev : Even e := Nat.not_odd_iff_even.mp he
      by_cases he0 : e=0
      · subst e; simp
      · have HH := integral_even_three_exponent e 1 (by omega) hev (by decide) (by decide)
        simp only [Nat.mul_one] at HH
        simp [HH,he]
  · by_cases he0 : e=0
    · subst e; simp
    · have hh : Nat.Coprime p 3 := (hp.coprime_iff_not_dvd).2
        (fun h => hp3 (((Nat.prime_three.dvd_iff_eq hp.ne_one).mp h).symm))
      have hb : 1<p^e := by
        have h := Nat.pow_le_pow_right hp.pos (show 1≤e by omega)
        rw [Nat.pow_one] at h
        have hp' := hp.one_lt
        omega
      have HH := integral_if_coprime_three _ hb hpo.pow (hh.pow_left e)
      simp [HH,hp3]

#print axioms A166102.odd_prime_power_iff


theorem square_of_even_factors (v : Nat) (hv : v≠0)
    (he : ∀ p : Nat, p.Prime → Even (v.factorization p)) : IsSquare v := by
  let b := ∏ p∈v.primeFactors, p^(v.factorization p/2)
  refine ⟨b,?_⟩
  rw [← pow_two]
  calc
    v = ∏ p∈v.primeFactors, p^(v.factorization p) := Nat.prod_primeFactors_pow_factorization hv
    _ = b^2 := by
      unfold b
      rw [← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro p hp
      rw [← pow_mul]
      obtain ⟨d,hd⟩ := he p (Nat.prime_of_mem_primeFactors hp)
      congr 1
      omega

/-- An odd nonsquare modulus has a Jacobi-negative residue. -/
theorem neg_residue_prime (p : Nat) (hp : p.Prime) (hp2 : p≠2) :
    ∃ a : Nat, jacobiSym a p = -1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨a,ha⟩ := FiniteField.exists_nonsquare (F:=ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  refine ⟨a.val,ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr ?_⟩
  rwa [Int.cast_natCast,ZMod.natCast_zmod_val]

theorem neg_residue_of_not_square (v : Nat) (ho : Odd v) (hv : ¬IsSquare v) :
    ∃ u : Nat, jacobiSym u v=-1 := by
  classical
  have hv0 := ho.pos.ne'
  have hb : ∃ p, p.Prime ∧ Odd (v.factorization p) := by
    by_contra hh
    apply hv
    apply square_of_even_factors v hv0
    intro p hp
    exact Nat.not_odd_iff_even.mp (fun hp' => hh ⟨p,hp,hp'⟩)
  obtain ⟨p,hp,hodd⟩ := hb
  have hd : p∣v := (hp.dvd_iff_one_le_factorization hv0).mpr hodd.pos
  have hp2 : p≠2 := by
    intro h
    subst p
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)
  let e := v.factorization p
  let w := v / p^e
  have hprod : p^e*w=v := Nat.ordProj_mul_ordCompl_eq_self v p
  have hcw : Nat.Coprime p w := Nat.coprime_ordCompl hp hv0
  have hw0 : w≠0 := (Nat.ordCompl_pos p hv0).ne'
  obtain ⟨a,ha⟩ := neg_residue_prime p hp hp2
  obtain ⟨u,hu,hw⟩ := Nat.chineseRemainder (hcw.pow_left e) a 1
  have hup : u ≡ a [MOD p] := hu.of_dvd (by simpa using Nat.pow_dvd_pow p hodd.pos)
  refine ⟨u,?_⟩
  rw [← hprod,jacobiSym.mul_right' _ (pow_ne_zero _ hp.ne_zero) hw0,jacobiSym.pow_right,
    jacobi_congr hup,ha,jacobi_congr hw,Nat.cast_one,jacobiSym.one_left,mul_one]
  obtain ⟨d,hd⟩ := hodd
  change e=2*d+1 at hd
  rw [hd,pow_succ,pow_mul]
  norm_num

theorem integral_nonsquare (t v : Nat) (ho : Odd v) (hc : Nat.Coprime 3 v)
    (hv : ¬IsSquare v) : 3^(2*t+1)*v ∣ positiveSum (3^(2*t+1)*v) := by
  obtain ⟨a,ha⟩ := neg_residue_of_not_square v ho hv
  apply integral_crt (2*t+1) v a (by omega) ho hc
  rw [ha,pow_succ,pow_mul]
  norm_num

#print axioms A166102.integral_nonsquare


theorem jacobi_of_square (n v : Nat) (hv : IsSquare v) (hc : Nat.Coprime n v) :
    jacobiSym n v=1 := by
  obtain ⟨w,hw⟩ := hv
  have hcw : Nat.Coprime n w := hc.coprime_dvd_right ⟨w,hw⟩
  rw [hw,← pow_two,jacobiSym.pow_right]
  apply jacobiSym.sq_one
  simpa only [Int.gcd_natCast_natCast] using hcw.gcd_eq_one

theorem jacobi_coprime {n m : Nat} (hm : 0<m) (h : jacobiSym n m=1) :
    Nat.Coprime n m := by
  let _ : NeZero m := ⟨hm.ne'⟩
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hn
  have Hzero : jacobiSym n m=0 := jacobiSym.eq_zero_iff_not_coprime.mpr (by
    rwa [Int.gcd_natCast_natCast])
  omega

theorem pos_square_iff (t v n : Nat) (hv0 : 0<v) (hv : IsSquare v) :
    n ∈ positives (3^(2*t+1)*v) ↔
      0<n ∧ n<3^(2*t+1)*v ∧ n%3=1 ∧ Nat.Coprime n v := by
  let a := 3^(2*t+1)
  have ha0 : 0<a := Nat.pow_pos (by decide)
  change n∈positives (a*v) ↔ 0<n ∧ n<a*v ∧ n%3=1 ∧ Nat.Coprime n v
  constructor
  · intro hn
    obtain ⟨h₁,h₂,hj⟩ := mem_pos hn
    have hc := (Nat.coprime_mul_iff_right.mp (jacobi_coprime (Nat.mul_pos ha0 hv0) hj)).2
    rw [jacobiSym.mul_right' _ ha0.ne' hv0.ne',jacobi_of_square n v hv hc,mul_one] at hj
    exact ⟨h₁,h₂,(jacobi_three_odd n t).mp hj,hc⟩
  · rintro ⟨hn0,hn,h₃,hc⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn0,by omega⟩,?_⟩
    rw [jacobiSym.mul_right' _ ha0.ne' hv0.ne', jacobi_of_square n v hv hc,mul_one]
    exact (jacobi_three_odd n t).mpr h₃

theorem total_square_mod (t v : Nat) (hv0 : 0<v) (hc : Nat.Coprime 3 v)
    (hv : IsSquare v) :
    positiveSum (3^(2*t+1)*v) ≡ v.totient*positiveSum (3^(2*t+1)) [MOD 3^(2*t+1)] := by
  let a := 3^(2*t+1)
  let m := a*v
  let R := (range v).filter (fun y => v.Coprime y)
  let f := fun n : Nat => (n%a,n%v)
  have ha0 : 0<a := Nat.pow_pos (by decide)
  have hm0 : 0<m := Nat.mul_pos ha0 hv0
  have h3a : 3∣a := dvd_pow_self 3 (show 2*t+1≠0 by omega)
  have hac : Nat.Coprime a v := hc.pow_left _
  have hp (n : Nat) : n∈positives m ↔ 0<n ∧ n<m ∧ n%3=1 ∧ Nat.Coprime n v :=
    pos_square_iff t v n hv0 hv
  have ha (y : Nat) : y∈positives a ↔ 0<y ∧ y<a ∧ y%3=1 := by
    constructor
    · intro H
      obtain ⟨h₀,h₁,h₂⟩ := mem_pos H
      exact ⟨h₀,h₁,(jacobi_three_odd y t).mp h₂⟩
    · rintro ⟨hy₀,hy,hy₃⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hy₀,by omega⟩,(jacobi_three_odd y t).mpr hy₃⟩
  have HM : Set.MapsTo f (positives m) ((positives a)×ˢR : Finset (Nat × Nat)) := by
    intro n hn
    obtain ⟨hn₀,hn',h3,hv'⟩ := (hp n).mp hn
    change (n%a,n%v)∈(positives a)×ˢR
    rw [Finset.mem_product,(ha _)]
    have he : (n%a)%3=1 := (Nat.mod_mod_of_dvd n h3a).trans h3
    refine ⟨⟨?_,Nat.mod_lt _ ha0,he⟩,?_⟩
    · by_contra h
      have hh : n%a=0 := by omega
      rw [hh] at he
      omega
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ hv0),?_⟩
      exact (Nat.coprime_iff_gcd_eq_one.mpr ((Nat.mod_modEq n v).gcd_eq.trans hv'.gcd_eq_one)).symm
  have HI : Set.InjOn f (positives m) := by
    intro b hb c hC he
    have hh : b ≡ c [MOD a*v] := (Nat.modEq_and_modEq_iff_modEq_mul hac).mp
      ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
    exact hh.eq_of_lt_of_lt ((hp b).mp hb).2.1 ((hp c).mp hC).2.1
  have HS : Set.SurjOn f (positives m) ((positives a)×ˢR : Finset (Nat × Nat)) := by
    rintro ⟨b,c⟩ hbc
    have ⟨hb,hc⟩ := Finset.mem_product.mp hbc
    have ⟨hb₀,hb',hb3⟩ := (ha b).mp hb
    have ⟨hc',hc''⟩ := Finset.mem_filter.mp hc
    obtain ⟨u,hu,hv⟩ := Nat.chineseRemainder hac b c
    let n := u%m
    have he₁ : n%a=b := by
      change u%m%a=b
      rw [Nat.mod_mod_of_dvd u (Nat.dvd_mul_right a v)]
      exact (show u%a=b%a from hu).trans (Nat.mod_eq_of_lt hb')
    have he₂ : n%v=c := by
      change u%m%v=c
      rw [Nat.mod_mod_of_dvd u (Nat.dvd_mul_left v a)]
      exact (show u%v=c%v from hv).trans (Nat.mod_eq_of_lt (Finset.mem_range.mp hc'))
    have hn3 : n%3=1 := by rw [← Nat.mod_mod_of_dvd n h3a,he₁,hb3]
    have hnc : Nat.Coprime n v := Nat.coprime_iff_gcd_eq_one.mpr (by
      rw [← (Nat.mod_modEq n v).gcd_eq,he₂]
      exact hc''.symm.gcd_eq_one)
    have hn0 : 0<n := by
      by_contra h
      have hh : n=0 := by omega
      rw [hh] at hn3
      omega
    exact ⟨n,(hp n).mpr ⟨hn0,Nat.mod_lt _ hm0,hn3,hnc⟩,Prod.ext he₁ he₂⟩
  have Hsum :
      (∑ n∈positives m,(n:ZMod a)) = ∑ w∈((positives a)×ˢR), (w.1:ZMod a) :=
    Finset.sum_nbij f HM HI HS (by
      intro n hn
      change (n:ZMod a) = ((n%a:Nat):ZMod a)
      rw [ZMod.natCast_mod])
  rw [Finset.sum_product_right] at Hsum
  change (∑ n∈positives m, (n:ZMod a)) = ∑ _∈R, ∑ y∈positives a, (y:ZMod a) at Hsum
  rw [Finset.sum_const,nsmul_eq_mul] at Hsum
  change positiveSum m ≡ v.totient*positiveSum a [MOD a]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [Nat.cast_mul,Nat.cast_sum,positiveSum,id,Nat.totient,R] using Hsum

theorem square_component_criterion (t v : Nat) (ho : Odd v) (hc : Nat.Coprime 3 v)
    (hv : IsSquare v) : 3^(2*t+1)*v ∣ positiveSum (3^(2*t+1)*v) ↔ 3∣ v.totient := by
  let a := 3^(2*t+1)
  let b := 3^(2*t)
  let m := a*v
  have ha : a=3*b := by dsimp [a,b]; rw [pow_succ,mul_comm]
  have hb : 0<b := Nat.pow_pos (by decide)
  have hv0 := ho.pos
  have ha_min : 3≤a := by omega
  have hm : 1<m := by
    have H := Nat.le_mul_of_pos_right a hv0
    change 1<a*v
    omega
  have hmo : Odd m := ((show Odd (3:Nat) by decide).pow).mul ho
  have hposs : v∣positiveSum m := hc.symm.dvd_of_dvd_mul_left
    (Nat.dvd_trans (Nat.dvd_mul_left _ _) (three_ann m hm hmo))
  have hm_iff : m∣positiveSum m ↔ a∣positiveSum m :=
    ⟨fun h => Nat.dvd_trans (Nat.dvd_mul_right a v) h,
     fun h => (hc.pow_left _).mul_dvd_of_dvd_of_dvd h hposs⟩
  rw [hm_iff]
  have H := total_square_mod t v hv0 hc hv
  change positiveSum m ≡ v.totient*positiveSum a [MOD a] at H
  have HD : a∣positiveSum m ↔ a∣v.totient*positiveSum a := by
    change positiveSum m % a = (v.totient*positiveSum a)%a at H
    simp only [Nat.dvd_iff_mod_eq_zero,H]
  rw [HD]
  let S := positiveSum a
  let V := v.totient
  have Htwo : 2*S+b=3*b*b := odd_three_power_sum t
  have HP : 2*(V*S)+V*b = (3*b)*(V*b) := by
    calc
      _ = V*(2*S+b) := by ring
      _ = _ := by rw [Htwo]; ring
  have hodd : Odd a := (show Odd (3:Nat) by decide).pow
  change a∣V*S ↔ 3∣V
  constructor
  · intro h
    have h1 : a∣2*(V*S) := Nat.dvd_mul_left_of_dvd h 2
    have h2 : a∣2*(V*S)+V*b := by rw [HP,ha]; exact Nat.dvd_mul_right _ _
    have h3 := Nat.dvd_sub h2 h1
    rw [show 2*(V*S)+V*b-2*(V*S)=V*b by omega,ha] at h3
    exact Nat.dvd_of_mul_dvd_mul_right hb h3
  · intro h
    have h1 : a∣V*b := ha.symm ▸ Nat.mul_dvd_mul_right h b
    have h2 : a∣2*(V*S)+V*b := by rw [HP,ha]; exact Nat.dvd_mul_right _ _
    have h3 := Nat.dvd_sub h2 h1
    have he : 2*(V*S)+V*b-V*b=2*(V*S) := by omega
    rw [he] at h3
    exact hodd.coprime_two_right.dvd_of_dvd_mul_left h3

#print axioms A166102.square_component_criterion


theorem totient_three_iff (v : Nat) (hv : 0<v) (hc : Nat.Coprime 3 v) :
    3∣v.totient ↔ ∃ p, p.Prime ∧ p∣v ∧ p%3=1 := by
  rw [Nat.totient_eq_prod_factorization hv.ne']
  change (3∣∏ p∈v.factorization.support, p^(v.factorization p-1)*(p-1)) ↔ _
  rw [Nat.prime_three.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨p,hp,H⟩
    rw [Nat.support_factorization] at hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬3∣v := (Nat.prime_three.coprime_iff_not_dvd).mp hc
    have H' := (Nat.prime_three.dvd_mul).mp H
    rcases H' with hpow|hm
    · exact False.elim (hnd (Nat.dvd_trans (Nat.prime_three.dvd_of_dvd_pow hpow) hpd))
    · have hz := Nat.mod_eq_zero_of_dvd hm
      have h₂ := hp'.two_le
      exact ⟨p,hp',hpd,by omega⟩
  · rintro ⟨p,hp,hpd,H⟩
    have hp' : p∈v.factorization.support := by
      rw [Nat.support_factorization]
      exact Nat.mem_primeFactors.mpr ⟨hp,hpd,hv.ne'⟩
    have hd : 3∣p-1 := by
      apply Nat.dvd_of_mod_eq_zero
      have hh := hp.two_le
      omega
    exact ⟨p,hp',Nat.dvd_mul_left_of_dvd hd _⟩

theorem factors_five_iff (b : Nat) (ho : Odd b) (hc : Nat.Coprime 3 b) :
    (¬3∣(b^2).totient) ↔ ∀ p, p.Prime → p∣b → p%6=5 := by
  have HT := totient_three_iff (b^2) (Nat.pow_pos ho.pos) (hc.pow_right 2)
  constructor
  · intro H p hp hd
    have hN := mt HT.mpr H
    have hp2 : p%2=1 := by
      by_cases h : p%2=0
      · exact False.elim (ho.not_two_dvd_nat (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h) hd))
      · omega
    have hp30 : p%3≠0 := by
      intro h
      exact (Nat.prime_three.coprime_iff_not_dvd.mp hc)
        (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h) hd)
    have hp31 : p%3≠1 := by
      intro h
      have hb2 : p∣b^2 := Nat.dvd_trans hd (by
        rw [pow_two]
        exact Nat.dvd_mul_right _ _)
      exact hN ⟨p,hp,hb2,h⟩
    omega
  · intro H hd
    obtain ⟨p,hp,hpb,hp₃⟩ := HT.mp hd
    have hp₆ := H p hp (hp.dvd_of_dvd_pow hpb)
    omega

theorem odd_factor (a b : Nat) (hab : a∣b) (hb : Odd b) : Odd a := by
  apply Nat.not_even_iff_odd.mp
  intro h
  exact hb.not_two_dvd_nat (Nat.dvd_trans (even_iff_two_dvd.mp h) hab)

theorem pow3_product (t b : Nat) : 3^(2*t+1)*b^2 = 3*(3^t*b)^2 := by
  rw [mul_pow,← pow_mul,show t*2=2*t by omega,pow_succ]
  ring

/-- Exact event-level form of A166102 = 3·A166103 for every odd modulus. -/
theorem article (m : Nat) (ho : Odd m) :
    (¬m∣positiveSum m) ↔
      ∃ c : Nat, m=3*c^2 ∧ ∀ p, p.Prime → p∣c → p=3 ∨ p%6=5 := by
  constructor
  · intro h
    have hm : 1<m := by
      have hm0 := ho.pos
      by_contra h'
      have hm1 : m=1 := by omega
      exact h (hm1.symm ▸ Nat.one_dvd (positiveSum m))
    let e := m.factorization 3
    let v := m / 3^e
    have hmv : 3^e*v=m := Nat.ordProj_mul_ordCompl_eq_self m 3
    have hcv : Nat.Coprime 3 v := Nat.coprime_ordCompl Nat.prime_three ho.pos.ne'
    have hov : Odd v := odd_factor _ _ (hmv ▸ Nat.dvd_mul_left _ _) ho
    have he0 : 0<e := by
      by_contra hE
      have H : e=0 := by omega
      have Hmv : v=m := by simpa [H] using hmv
      exact h (integral_if_coprime_three m hm ho (Hmv ▸ hcv.symm))
    have he : Odd e := by
      by_contra h'
      have H := integral_even_three_exponent e v he0 (Nat.not_odd_iff_even.mp h') hov hcv
      exact h (hmv ▸ H)
    obtain ⟨t,ht⟩ := he
    have hv : IsSquare v := by
      by_contra h'
      have H := integral_nonsquare t v hov hcv h'
      rw [← ht] at H
      exact h (hmv ▸ H)
    have hmv' : 3^(2*t+1)*v=m := by rw [← ht,hmv]
    have hnφ : ¬3∣v.totient := by
      intro H
      exact h (hmv' ▸ (square_component_criterion t v hov hcv hv).mpr H)
    obtain ⟨b,hvb⟩ := hv
    have hvb' : v=b^2 := by simpa only [pow_two] using hvb
    have hd : b∣v := ⟨b,hvb⟩
    have hb := odd_factor b v hd hov
    have hbc := hcv.coprime_dvd_right hd
    have hfac := (factors_five_iff b hb hbc).mp (hvb' ▸ hnφ)
    refine ⟨3^t*b,?_,?_⟩
    · rw [← pow3_product,← hvb',hmv']
    · intro p hp hd
      rcases hp.dvd_mul.mp hd with h₁|h₂
      · exact Or.inl ((Nat.prime_three.dvd_iff_eq hp.ne_one).mp
          (hp.dvd_of_dvd_pow h₁)).symm
      · exact Or.inr (hfac p hp h₂)
  · rintro ⟨c,hmc,hfac⟩
    have hc0 : 0<c := by
      by_contra hc0
      have hcz : c=0 := by omega
      rw [hcz] at hmc
      have H := ho.pos
      omega
    let t := c.factorization 3
    let b := c / 3^t
    have hcb : 3^t*b=c := Nat.ordProj_mul_ordCompl_eq_self c 3
    have hbc : Nat.Coprime 3 b := Nat.coprime_ordCompl Nat.prime_three hc0.ne'
    have hco : Odd c := odd_factor _ _ (hmc.symm ▸ (by rw [pow_two,← Nat.mul_assoc]; exact Nat.dvd_mul_left _ _)) ho
    have hbd : b∣c := hcb ▸ Nat.dvd_mul_left _ _
    have hbo := odd_factor _ _ hbd hco
    have H : ∀ p, p.Prime → p∣b → p%6=5 := by
      intro p hp hpb
      rcases hfac p hp (Nat.dvd_trans hpb hbd) with h₁|h₂
      · subst p
        exact False.elim ((Nat.prime_three.coprime_iff_not_dvd.mp hbc) hpb)
      · exact h₂
    have Hφ := (factors_five_iff b hbo hbc).mpr H
    have hEq : 3^(2*t+1)*b^2=m := by rw [pow3_product,hcb,← hmc]
    intro hm
    have hc' := (square_component_criterion t (b^2) hbo.pow (hbc.pow_right _)
      (by exact IsSquare.sq _)).mp (hEq.symm ▸ hm)
    exact Hφ hc'

/-- Exact sequence sum including the harmless endpoint when the modulus is 1. -/
def oeisSum (m : Nat) : Nat := ((Icc 1 m).filter (fun n : Nat => jacobiSym n m=1)).sum id

theorem oeis_eq (m : Nat) (hm : 1<m) : oeisSum m=positiveSum m := by
  have H : (Icc 1 m).filter (fun n : Nat => jacobiSym n m=1)=positives m := by
    ext n
    simp only [Finset.mem_filter,Finset.mem_Icc,positives]
    constructor
    · rintro ⟨⟨hn₀,hn⟩,h⟩
      have hN : n≠m := by
        intro hN
        subst n
        rw [jacobiSym.mod_left,← Int.natCast_mod,Nat.mod_self,Nat.cast_zero,
          jacobiSym.zero_left hm] at h
        omega
      exact ⟨⟨hn₀,by omega⟩,h⟩
    · rintro ⟨⟨h₁,h₂⟩,h⟩
      exact ⟨⟨h₁,by omega⟩,h⟩
  unfold oeisSum positiveSum
  rw [H]

theorem oeis_article (m : Nat) (ho : Odd m) :
    (¬m∣oeisSum m) ↔
      ∃ c : Nat, m=3*c^2 ∧ ∀ p, p.Prime → p∣c → p=3 ∨ p%6=5 := by
  by_cases h : 1<m
  · rw [oeis_eq m h]
    exact article m ho
  · have h₁ : m=1 := by have H := ho.pos; omega
    subst m
    simp only [Nat.one_dvd,not_true, false_iff]
    rintro ⟨c,H,_⟩
    have he : 3∣1 := ⟨c^2,H⟩
    omega

#print axioms A166102.article
#print axioms A166102.oeis_article



/-- The positive integers listed by A166104, before squaring them. -/
def goodBase (c : Nat) : Prop := 0<c ∧
  ∀ p, p.Prime → p∣c → p=3 ∨ p%6=5

/-- The positive odd moduli selected by the original Jacobi-sum test. -/
def exceptional (m : Nat) : Prop := Odd m ∧ ¬m∣oeisSum m

theorem exceptional_iff (m : Nat) :
    exceptional m ↔ ∃ c, goodBase c ∧ m=3*c^2 := by
  constructor
  · rintro ⟨ho,h⟩
    obtain ⟨c,he,hc⟩ := (oeis_article m ho).mp h
    have hc0 : 0<c := by
      by_contra H
      have hc' : c=0 := by omega
      rw [hc'] at he
      have hp := ho.pos
      omega
    exact ⟨c,⟨hc0,hc⟩,he⟩
  · rintro ⟨c,hc,rfl⟩
    have hco : Odd c := Nat.not_even_iff_odd.mp (by
      intro he
      rcases hc.2 2 Nat.prime_two (even_iff_two_dvd.mp he) with h|h <;> omega)
    have ho : Odd (3*c^2) := (show Odd (3:Nat) by decide).mul hco.pow
    exact ⟨ho,(oeis_article _ ho).mpr ⟨c,rfl,hc.2⟩⟩

theorem goodBase_cofinal (B : Nat) : ∃ c, B≤c ∧ goodBase c := by
  refine ⟨3^B,(Nat.lt_pow_self (by decide : 1<(3:Nat))).le, Nat.pow_pos (by decide),?_⟩
  intro p hp hd
  exact Or.inl ((Nat.prime_three.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hd)).symm

theorem exceptional_cofinal (B : Nat) : ∃ m, B≤m ∧ exceptional m := by
  obtain ⟨c,hc,H⟩ := goodBase_cofinal B
  have hc2 : c≤c^2 := by
    have hh := Nat.le_mul_of_pos_right c H.1
    simpa only [pow_two] using hh
  have hc3 := Nat.le_mul_of_pos_left (c^2) (by decide : 0<(3:Nat))
  exact ⟨3*c^2,Nat.le_trans hc (Nat.le_trans hc2 hc3),(exceptional_iff _).mpr ⟨c,H,rfl⟩⟩

/-- The increasing enumeration of an unbounded predicate, indexed from zero. -/
noncomputable def enumerate (P : Nat→Prop) (H : ∀ B, ∃ n, B≤n ∧ P n) (j : Nat) : Nat :=
  open Classical in
  match j with
  | 0 => Nat.find (H 0)
  | j+1 => Nat.find (H (enumerate P H j+1))

theorem enumerate_spec (P : Nat→Prop) (H : ∀ B, ∃ n, B≤n ∧ P n) (j : Nat) :
    P (enumerate P H j) := by
  classical
  cases j with
  | zero => exact (Nat.find_spec (H 0)).2
  | succ j => exact (Nat.find_spec (H (enumerate P H j+1))).2

theorem enumerate_strict (P : Nat→Prop) (H : ∀ B, ∃ n, B≤n ∧ P n) :
    StrictMono (enumerate P H) := by
  classical
  apply strictMono_nat_of_lt_succ
  intro j
  exact (Nat.find_spec (H (enumerate P H j+1))).1

theorem enumerate_reaches (P : Nat→Prop) (H : ∀ B, ∃ n, B≤n ∧ P n) (m : Nat) :
    (∃ j, enumerate P H j=m) ↔ P m := by
  classical
  constructor
  · rintro ⟨j,rfl⟩
    exact enumerate_spec P H j
  · intro h
    let f := enumerate P H
    have Hlower : ∀ j, j≤f j := by
      intro j
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        have hh := enumerate_strict P H (show j<j+1 by omega)
        change f j<f (j+1) at hh
        omega
    have hex : ∃ j, m≤f j := ⟨m,Hlower m⟩
    let j := Nat.find hex
    have hj : m≤f j := Nat.find_spec hex
    refine ⟨j,Nat.le_antisymm ?_ hj⟩
    change f j≤m
    cases he : j with
    | zero =>
      change enumerate P H 0≤m
      exact Nat.find_min' (H 0) ⟨Nat.zero_le _,h⟩
    | succ k =>
      have hlt : f k<m := by
        by_contra h'
        have hk := Nat.find_min' hex (show m≤f k by omega)
        change j≤k at hk
        omega
      change enumerate P H (k+1)≤m
      exact Nat.find_min' (H (enumerate P H k+1)) ⟨by change f k+1≤m; omega,h⟩

theorem strictly_sorted_unique (f g : Nat→Nat) (hf : StrictMono f) (hg : StrictMono g)
    (H : ∀ m, (∃ i, f i=m) ↔ (∃ j, g j=m)) :
    ∀ n, f n=g n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h₁ : f n<g n
    · obtain ⟨j,hj⟩ := (H (f n)).mp ⟨n,rfl⟩
      have hh : g j<g n := hj.symm ▸ h₁
      have hjn := hg.lt_iff_lt.mp hh
      have he := ih j hjn
      have hlt := hf hjn
      omega
    · by_cases h₂ : g n<f n
      · obtain ⟨j,hj⟩ := (H (g n)).mpr ⟨n,rfl⟩
        have hh : f j<f n := hj.symm ▸ h₂
        have hjn := hf.lt_iff_lt.mp hh
        have he := ih j hjn
        have hlt := hg hjn
        omega
      · omega

/-- The three sequences, offset so index zero is the first OEIS term. -/
noncomputable def a166104 : Nat→Nat := enumerate goodBase goodBase_cofinal
noncomputable def a166103 (n : Nat) : Nat := a166104 n ^ 2
noncomputable def a166102 : Nat→Nat := enumerate exceptional exceptional_cofinal

/-- Termwise equality in the original OEIS conjecture. -/
theorem termwise (n : Nat) : a166102 n=3*a166103 n := by
  apply strictly_sorted_unique a166102 (fun j => 3*a166103 j)
  · exact enumerate_strict exceptional exceptional_cofinal
  · intro a b hab
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left
      (enumerate_strict goodBase goodBase_cofinal hab) (by decide)) (by decide)
  · intro m
    change (∃ j, enumerate exceptional exceptional_cofinal j=m) ↔
      (∃ j, 3*(enumerate goodBase goodBase_cofinal j)^2=m)
    rw [enumerate_reaches]
    constructor
    · intro H
      obtain ⟨c,hc,rfl⟩ := (exceptional_iff m).mp H
      obtain ⟨j,hj⟩ := (enumerate_reaches goodBase goodBase_cofinal c).mpr hc
      exact ⟨j,by rw [hj]⟩
    · rintro ⟨j,rfl⟩
      exact (exceptional_iff _).mpr
        ⟨enumerate goodBase goodBase_cofinal j,enumerate_spec goodBase goodBase_cofinal j,rfl⟩

#print axioms A166102.termwise

end A166102
