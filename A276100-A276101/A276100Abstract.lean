import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.Basic

namespace A276100

set_option maxRecDepth 10000
set_option maxHeartbeats 0

open Finset
open scoped BigOperators

def supported (k : Nat) : Prop := k=2 ∨ k=3 ∨ k=5
def c (k : Nat) := 30/k
def d (k : Nat) := if k=5 then 3 else 5
def e (k : Nat) := if k=2 then 3 else 2
def height (k n : Nat) := (c k-1)*n/k

theorem setup (k : Nat) (hk : supported k) :
    Nat.Prime k ∧ 0<k ∧ c k≥1 ∧ d k+e k≤c k ∧
    k ∣ c k-1 ∧ k*c k=30 ∧ (30/d k)*d k=30 ∧ (30/e k)*e k=30 ∧
    0<30/d k ∧ 0<30/e k := by
  rcases hk with rfl|rfl|rfl <;> decide +revert

theorem balance (k n : Nat) (hk : supported k) : n+k*height k n=c k*n := by
  have h := (setup k hk).2.2.2.2.1
  unfold height
  rw [Nat.mul_div_cancel' (Nat.dvd_mul_right_of_dvd h n),Nat.sub_mul,Nat.one_mul]
  have hb := Nat.le_mul_of_pos_left n (show 0<c k from (setup k hk).2.2.1)
  omega

def budget (k t s : Nat) : Prop :=
    s/(30/d k) + s/(30/e k) + (s/k+(k-t))/k ≤ s/k + (s/30+(k-t))/k

theorem smallBudget2 : ∀ t : Fin 2, 0<t.val → ∀ s : Fin 60, budget 2 t.val s.val := by unfold budget; decide +revert
theorem smallBudget3 : ∀ t : Fin 3, 0<t.val → ∀ s : Fin 90, budget 3 t.val s.val := by unfold budget; decide +revert
theorem smallBudget5 : ∀ t : Fin 5, 0<t.val → ∀ s : Fin 150, budget 5 t.val s.val := by unfold budget; decide +revert

theorem budget_all (k t s : Nat) (hk : supported k) (ht : 0<t) (hlt : t<k) : budget k t s := by
  rcases hk with rfl|rfl|rfl
  · have H := smallBudget2 ⟨t,hlt⟩ ht ⟨s%60,by omega⟩
    change (s%60)/6 + (s%60)/10 + ((s%60)/2+(2-t))/2 ≤
      (s%60)/2 + ((s%60)/30+(2-t))/2 at H
    change s/6 + s/10 + (s/2+(2-t))/2 ≤ s/2 + (s/30+(2-t))/2
    omega
  · have H := smallBudget3 ⟨t,hlt⟩ ht ⟨s%90,by omega⟩
    change (s%90)/6 + (s%90)/15 + ((s%90)/3+(3-t))/3 ≤
      (s%90)/3 + ((s%90)/30+(3-t))/3 at H
    change s/6 + s/15 + (s/3+(3-t))/3 ≤ s/3 + (s/30+(3-t))/3
    omega
  · have H := smallBudget5 ⟨t,hlt⟩ ht ⟨s%150,by omega⟩
    change (s%150)/10 + (s%150)/15 + ((s%150)/5+(5-t))/5 ≤
      (s%150)/5 + ((s%150)/30+(5-t))/5 at H
    change s/10 + s/15 + (s/5+(5-t))/5 ≤ s/5 + (s/30+(5-t))/5
    omega

theorem small_t (k : Nat) (hk : supported k) :
    ∀ q n : Fin k, q.val≠0 → n.val≠0 →
      ∃ t : Fin k, t.val>0 ∧ (q.val*t.val)%k=n.val := by
  rcases hk with rfl|rfl|rfl <;> decide +revert

theorem small_inj (k : Nat) (hk : supported k) :
    ∀ q x y : Fin k, q.val≠0 → (q.val*x.val)%k=(q.val*y.val)%k → x.val=y.val := by
  rcases hk with rfl|rfl|rfl <;> decide +revert

theorem inverse_residue (k q n : Nat) (hk : supported k) (hq : q%k≠0) (hn : n%k≠0) :
    ∃ t, 0<t ∧ t<k ∧ (q*t)%k=n%k := by
  have hk' := (setup k hk).2.1
  obtain ⟨t, ht, he⟩ := small_t k hk ⟨q%k,Nat.mod_lt _ hk'⟩ ⟨n%k,Nat.mod_lt _ hk'⟩ hq hn
  refine ⟨t.val,ht,t.isLt,?_⟩
  change (q%k*t.val)%k=n%k at he
  rw [Nat.mul_mod q t.val k, Nat.mod_eq_of_lt t.isLt]
  exact he

theorem residue_eq (k q x t : Nat) (hk : supported k) (hq : q%k≠0) (ht : t<k)
    (he : (q*x)%k=(q*t)%k) : x%k=t := by
  have hk' := (setup k hk).2.1
  rw [Nat.mul_mod q x k,Nat.mul_mod q t k,Nat.mod_eq_of_lt ht] at he
  exact small_inj k hk ⟨q%k,Nat.mod_lt _ hk'⟩ ⟨x%k,Nat.mod_lt _ hk'⟩ ⟨t,ht⟩ hq he

def low (k q n t : Nat) := (n+q*(k-t))/(k*q)
def high (k q n t : Nat) := (c k*n+q*(k-t))/(k*q)
def Hits (k q n : Nat) := (Icc 1 (height k n)).filter (fun i => q ∣ n+k*i)

theorem low_rewrite (k q n t : Nat) (hq : 0<q) : low k q n t = (n/q+(k-t))/k := by
  rw [low, Nat.mul_comm k q, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hq]

theorem high_rewrite (k q n t : Nat) (hq : 0<q) :
    high k q n t = ((c k*n)/q+(k-t))/k := by
  exact low_rewrite k q (c k*n) t hq

theorem division_scaling (k a n q : Nat) (hk : k>0) (hm : k*a=30) :
    (30*n)/q/k=(a*n)/q := by
  rw [Nat.div_div_eq_div_mul,Nat.mul_comm q k]
  conv => lhs; rw [← hm,Nat.mul_assoc]
  exact Nat.mul_div_mul_left _ _ hk

theorem floor_inequality (k q n t : Nat) (hk : supported k) (hq : q>0) (ht : t>0) (hlt : t<k) :
    (d k*n)/q+(e k*n)/q+high k q n t ≤ (c k*n)/q+low k q n t := by
  obtain ⟨_,hp,_,_,_,hc,hd,he,hdp,hep⟩ := setup k hk
  have H := budget_all k t ((30*n)/q) hk ht hlt
  have ch := division_scaling k (c k) n q hp hc
  have dh := division_scaling (30/d k) (d k) n q hdp hd
  have eh := division_scaling (30/e k) (e k) n q hep he
  have nh : (30*n)/q/30=n/q := by simpa using division_scaling 30 1 n q (by decide) (by decide)
  unfold budget at H
  rw [ch,dh,eh,nh] at H
  simpa only [low_rewrite _ _ _ _ hq,high_rewrite _ _ _ _ hq] using H

#print axioms A276100.floor_inequality



def index (k q n t i : Nat) := (((n+k*i)/q)+(k-t))/k

theorem index_eq (k q n t i : Nat) (hk : supported k)
    (hq : q%k≠0) (ht : t>0) (hlt : t<k) (hqt : (q*t)%k=n%k)
    (hi : i∈Hits k q n) :
    index k q n t i * (k*q) = n+k*i+q*(k-t) := by
  have hd := (Finset.mem_filter.mp hi).2
  let x := (n+k*i)/q
  have hx : q*x=n+k*i := Nat.mul_div_cancel' hd
  have hxx : x%k=t := by
    apply residue_eq k q x t hk hq hlt
    rw [hx,hqt,Nat.add_mul_mod_self_left]
  have hxd : k ∣ x+(k-t) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,hxx,Nat.mod_eq_of_lt (show k-t<k by omega),
      show t+(k-t)=k by omega,Nat.mod_self]
  have hindex : k*index k q n t i=x+(k-t) := Nat.mul_div_cancel' hxd
  calc
    _ = q*(k*index k q n t i) := by ac_rfl
    _ = _ := by rw [hindex,Nat.mul_add,hx]

theorem card_hits (k q n t : Nat) (hk : supported k) (hq0 : q>0)
    (hq : q%k≠0) (ht : t>0) (hlt : t<k) (hqt : (q*t)%k=n%k) :
    (Hits k q n).card ≤ high k q n t - low k q n t := by
  let f := index k q n t
  have hk0 := (setup k hk).2.1
  have hprod : 0<k*q := Nat.mul_pos hk0 hq0
  have H (i : Nat) (hi : i∈Hits k q n) : f i*(k*q)=n+k*i+q*(k-t) :=
    index_eq k q n t i hk hq ht hlt hqt hi
  have hmaps (i : Nat) (hi : i∈Hits k q n) : f i ∈ Ioc (low k q n t) (high k q n t) := by
    obtain ⟨hil,hiu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
    rw [Finset.mem_Ioc]
    constructor
    · unfold low
      apply (Nat.div_lt_iff_lt_mul hprod).mpr
      rw [H i hi]
      have hpos : 0<k*i := Nat.mul_pos hk0 (by omega)
      omega
    · unfold high
      apply (Nat.le_div_iff_mul_le hprod).mpr
      rw [H i hi]
      have hle := Nat.mul_le_mul_left k hiu
      have hb := balance k n hk
      omega
  have hinj : Set.InjOn f ↑(Hits k q n) := by
    intro i hi j hj hij
    have hi' := H i hi
    have hj' := H j hj
    rw [hij,hj'] at hi'
    exact Nat.mul_left_cancel hk0 (show k*i=k*j by omega)
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  rwa [Nat.card_Ioc] at hcard

theorem full_layer (k q n : Nat) (hk : supported k) (hq0 : q>0)
    (hq : q%k≠0) (hn : n%k≠0) :
    (Hits k q n).card + ((d k*n)/q+(e k*n)/q) ≤ (c k*n)/q := by
  obtain ⟨t,ht,hlt,hqt⟩ := inverse_residue k q n hk hq hn
  have H := card_hits k q n t hk hq0 hq ht hlt hqt
  have Hf := floor_inequality k q n t hk hq0 ht hlt
  have hle : low k q n t ≤ high k q n t := by
    unfold low high
    exact Nat.div_le_div_right (by have hb := balance k n hk; omega)
  omega

#print axioms A276100.full_layer



def progression (k n : Nat) : Nat := ∏ i ∈ Icc 1 (height k n), (n+k*i)
def numerator (k n : Nat) : Nat := (c k*n).factorial * k^(height k n)
def denominator (k n : Nat) : Nat :=
  (d k*n).factorial * (e k*n).factorial * progression k n

theorem progression_term_pos (k n i : Nat) (hk : supported k) (hi : i∈Icc 1 (height k n)) :
    0<n+k*i := by
  have H := Nat.mul_pos (setup k hk).2.1 (show 0<i from (Finset.mem_Icc.mp hi).1)
  omega

theorem progression_factorization (k n p b : Nat) (hk : supported k) (hp : p.Prime)
    (hb : c k*n<b) :
    (progression k n).factorization p = ∑ j ∈ Ico 1 b, (Hits k (p^j) n).card := by
  unfold progression
  rw [Nat.factorization_prod_apply (fun _ hi => (progression_term_pos k n _ hk hi).ne')]
  have hfac (i : Nat) (hi : i∈Icc 1 (height k n)) :
      (n+k*i).factorization p = ∑ j ∈ Ico 1 b, if p^j ∣ n+k*i then 1 else 0 := by
    have hii := Nat.mul_le_mul_left k (Finset.mem_Icc.mp hi).2
    have hbal := balance k n hk
    have hib : Nat.log p (n+k*i) < b :=
      Nat.lt_of_le_of_lt (Nat.log_le_self p _) (by omega)
    rw [Nat.factorization_eq_card_pow_dvd_of_lt hp
        (progression_term_pos k n _ hk hi) (Nat.lt_pow_of_log_lt hp.one_lt hib)]
    exact Finset.card_filter _ _
  calc
    _ = ∑ i ∈ Icc 1 (height k n), ∑ j ∈ Ico 1 b, if p^j ∣ n+k*i then 1 else 0 :=
      Finset.sum_congr rfl hfac
    _ = ∑ j ∈ Ico 1 b, ∑ i ∈ Icc 1 (height k n), if p^j ∣ n+k*i then 1 else 0 := Finset.sum_comm
    _ = _ := by simp only [Hits, Finset.card_filter]

theorem hits_same_prime (k n j : Nat) (hn : n%k≠0) (hj : 1≤j) :
    (Hits k (k^j) n).card=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have h := (Finset.mem_filter.mp hi).2
  have hd : k ∣ n+k*i := Nat.dvd_trans (by simpa using Nat.pow_dvd_pow k hj) h
  have hs := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mul_mod_self_left] at hs
  exact hn hs

theorem factorial_layer (k q n : Nat) (hk : supported k) (hq : q>0) :
    (d k*n)/q + (e k*n)/q ≤ (c k*n)/q := by
  apply (Nat.le_div_iff_mul_le hq).mpr
  rw [Nat.add_mul]
  have h₁ := Nat.div_mul_le_self (d k*n) q
  have h₂ := Nat.div_mul_le_self (e k*n) q
  have h₃ := Nat.mul_le_mul_right n (setup k hk).2.2.2.1
  rw [Nat.add_mul] at h₃
  omega

theorem divisibility_strong (k n : Nat) (hk : supported k) (hn : n%k≠0) :
    denominator k n ∣ (c k*n).factorial := by
  have hprog : progression k n ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i hi => (progression_term_pos k n i hk hi).ne')
  apply (Nat.factorization_le_iff_dvd
    (mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)) hprog)
    (Nat.factorial_ne_zero _)).mp
  rw [Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · let b := c k*n+1
    have hb : c k*n<b := by dsimp [b]; omega
    have hd : d k*n<b := by
      have h := Nat.mul_le_mul_right n (setup k hk).2.2.2.1
      rw [Nat.add_mul] at h
      omega
    have he : e k*n<b := by
      have h := Nat.mul_le_mul_right n (setup k hk).2.2.2.1
      rw [Nat.add_mul] at h
      omega
    have H : ∀ j ∈ Ico 1 b,
        (d k*n)/(p^j) + (e k*n)/(p^j) + (Hits k (p^j) n).card ≤ (c k*n)/(p^j) := by
      intro j hj
      by_cases hpk : p=k
      · subst p
        rw [hits_same_prime k n j hn (Finset.mem_Ico.mp hj).1,Nat.add_zero]
        exact factorial_layer k _ n hk (Nat.pow_pos hp.pos)
      · have hmod : p^j%k≠0 := by
          intro Hmod
          have hkprime := (setup k hk).1
          have hh : k∣p := hkprime.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero Hmod)
          have hpne := hkprime.ne_one
          exact hpk ((hp.dvd_iff_eq hpne).mp hh)
        have hL := full_layer k (p^j) n hk (Nat.pow_pos hp.pos) hmod hn
        omega
    have HS := Finset.sum_le_sum H
    simp only [Finset.sum_add_distrib] at HS
    change ((d k*n).factorial * (e k*n).factorial * progression k n).factorization p ≤ _
    rw [Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)) hprog,
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
    simp only [Finsupp.add_apply]
    rw [progression_factorization k n p b hk hp hb,
      Nat.factorization_factorial hp (b:=b) (Nat.lt_of_le_of_lt (Nat.log_le_self _ _) hd),
      Nat.factorization_factorial hp (b:=b) (Nat.lt_of_le_of_lt (Nat.log_le_self _ _) he),
      Nat.factorization_factorial hp (b:=b) (Nat.lt_of_le_of_lt (Nat.log_le_self _ _) hb)]
    exact HS
  · simp only [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.le_refl]

/-- Arithmetic integrality of the factorial/progression expression for k ∤ n. -/
theorem article_arithmetic (k n : Nat) (hk : supported k) (hn : ¬ k∣n) :
    denominator k n ∣ numerator k n :=
  Nat.dvd_mul_right_of_dvd (divisibility_strong k n hk (by
    intro H; exact hn (Nat.dvd_of_mod_eq_zero H))) _

#print axioms A276100.article_arithmetic



theorem recurrence_product (G : ℝ→ℝ)
    (H : ∀ x>0, G (x+1)=x*G x) (a : ℝ) (ha : 0≤a) (m : Nat) :
    G (a+m+1) = (∏ i ∈ Icc 1 m, (a+i))*G (a+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp : 0 < a+m+1 := by positivity
    rw [show a+((m+1:Nat):ℝ)+1=(a+m+1)+1 by push_cast; ring, H _ hp, ih,
      Finset.prod_Icc_succ_top (by omega)]
    push_cast
    ring

theorem scale_product (k n m : Nat) (hk : (k:ℝ)≠0) :
    (k:ℝ)^m * (∏ i ∈ Icc 1 m, (n/k+(i:ℝ))) =
    ((∏ i ∈ Icc 1 m, (n+k*i) : Nat):ℝ) := by
  have hcard : (Icc 1 m).card=m := by rw [Nat.card_Icc,Nat.add_sub_cancel]
  rw [← hcard]
  simp only [hcard]
  calc
    _ = (∏ _i ∈ Icc 1 m, (k:ℝ)) * (∏ i ∈ Icc 1 m, (n/k+(i:ℝ))) := by
      rw [Finset.prod_const,hcard]
    _ = ∏ i ∈ Icc 1 m, ((k:ℝ)*(n/k+(i:ℝ))) := by rw [Finset.prod_mul_distrib]
    _ = _ := by
      push_cast
      apply Finset.prod_congr rfl
      intro i hi
      field_simp

/-- This verifies the recurrence bridge assuming the standard positive-axis
    recurrence and positivity of Gamma, without importing the Gamma library. -/
theorem recurrence_bridge (G : ℝ→ℝ)
    (H : ∀ x>0, G (x+1)=x*G x) (HP : ∀ x>0, 0<G x)
    (k n : Nat) (hk : supported k) :
    G ((n:ℝ)/k+1) / G ((c k*n:Nat)/(k:ℝ)+1) =
      (k:ℝ)^(height k n) / (progression k n : ℝ) := by
  have hkR : 0<(k:ℝ) := by exact_mod_cast (setup k hk).2.1
  have ha : 0≤(n:ℝ)/k := by positivity
  have HH := recurrence_product G H _ ha (height k n)
  have hb : (c k*n:Nat)/(k:ℝ) = (n:ℝ)/k+(height k n:ℝ) := by
    have hbal : (n:ℝ)+(k:ℝ)*(height k n:ℝ)=(c k*n:Nat) := by exact_mod_cast balance k n hk
    field_simp
    linarith
  have Hs := scale_product k n (height k n) hkR.ne'
  change (k:ℝ)^(height k n) * _ = (progression k n:ℝ) at Hs
  have Hp : (G ((n:ℝ)/k+1))≠0 := (HP _ (by positivity)).ne'
  rw [hb,HH,← Hs]
  by_cases h : (∏ i ∈ Icc 1 (height k n), ((n:ℝ)/k+i))=0
  · simp [h]
  · have Hcancel (x y z : ℝ) (hx : x≠0) (hy : y≠0) (hz : z≠0) :
        x/(y*x)=z/(z*y) := by field_simp
    exact Hcancel _ _ _ Hp h (pow_ne_zero _ hkR.ne')

#print axioms A276100.recurrence_bridge


noncomputable def gammaValue (G : ℝ→ℝ) (x : ℝ) : ℝ :=
  G (30*x+1)*G (x+1)/(G (15*x+1)*G (10*x+1)*G (6*x+1))

theorem gamma_rearrange (G : ℝ→ℝ) (F : ∀ m : Nat, G ((m:ℝ)+1)=m.factorial)
    (k n : Nat) (hk : supported k) :
    gammaValue G ((n:ℝ)/k)=
      ((c k*n).factorial:ℝ)/(((d k*n).factorial:ℝ)*(e k*n).factorial) *
      (G ((n:ℝ)/k+1)/G ((c k*n:Nat)/(k:ℝ)+1)) := by
  let z := (n:ℝ)/k
  have h30 : (30:ℝ)*z=(c k*n:Nat) := by
    rcases hk with rfl|rfl|rfl <;> dsimp [z,c] <;> push_cast <;> ring
  have hdens : G (15*z+1)*G (10*z+1)*G (6*z+1)=
      G ((d k*n:Nat)+1)*G ((e k*n:Nat)+1)*G ((c k*n:Nat)/(k:ℝ)+1) := by
    rcases hk with rfl|rfl|rfl <;> dsimp [z,c,d,e] <;> push_cast <;> ring_nf
  change G (30*z+1)*G (z+1)/(G (15*z+1)*G (10*z+1)*G (6*z+1)) = _
  rw [h30,hdens,F,F,F]
  simp only [div_eq_mul_inv,mul_inv_rev]
  dsimp [z]
  ring

theorem gamma_integrality_nonmultiple (G : ℝ→ℝ)
    (H : ∀ x>0, G (x+1)=x*G x) (HP : ∀ x>0, 0<G x)
    (F : ∀ m : Nat, G ((m:ℝ)+1)=m.factorial)
    (k n : Nat) (hk : supported k) (hn : ¬k∣n) :
    ∃ j : Nat, gammaValue G ((n:ℝ)/k)=j := by
  obtain ⟨j,hj⟩ := article_arithmetic k n hk hn
  refine ⟨j,?_⟩
  rw [gamma_rearrange G F k n hk, recurrence_bridge G H HP k n hk]
  have hR :
      ((c k*n).factorial:ℝ)/(((d k*n).factorial:ℝ)*(e k*n).factorial) *
      ((k:ℝ)^height k n/(progression k n:ℝ)) = (numerator k n:ℝ)/(denominator k n:ℝ) := by
    simp only [numerator,denominator,Nat.cast_mul,Nat.cast_pow,div_eq_mul_inv,mul_inv_rev]
    ring
  rw [hR,hj,Nat.cast_mul]
  have hden : denominator k n ≠ 0 := by
    unfold denominator
    exact mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Finset.prod_ne_zero_iff.mpr (fun i hi => (progression_term_pos k n i hk hi).ne'))
  have hc : (denominator k n:ℝ)≠0 := by exact_mod_cast hden
  field_simp

#print axioms A276100.gamma_integrality_nonmultiple


/-- Full analytic statement once the functional equations of Gamma and the
    separately checked integral-factorial case A211417 are supplied. -/
theorem gamma_integrality (G : ℝ→ℝ)
    (H : ∀ x>0, G (x+1)=x*G x) (HP : ∀ x>0, 0<G x)
    (F : ∀ m : Nat, G ((m:ℝ)+1)=m.factorial)
    (Fbase : ∀ m : Nat, (15*m).factorial*(10*m).factorial*(6*m).factorial ∣
      (30*m).factorial*m.factorial)
    (k n : Nat) (hk : supported k) :
    ∃ j : Nat, gammaValue G ((n:ℝ)/k)=j := by
  by_cases hd : k∣n
  · obtain ⟨m,rfl⟩ := hd
    let den := (15*m).factorial*(10*m).factorial*(6*m).factorial
    obtain ⟨j,hj⟩ := Fbase m
    refine ⟨j,?_⟩
    have hkR : (k:ℝ)≠0 := by exact_mod_cast (setup k hk).1.ne_zero
    have harg : ((k*m:Nat):ℝ)/(k:ℝ)=m := by push_cast; field_simp
    rw [harg]
    have harg0 : (30:ℝ)*m=(30*m:Nat) := by push_cast; ring
    have harg1 : (15:ℝ)*m=(15*m:Nat) := by push_cast; ring
    have harg2 : (10:ℝ)*m=(10*m:Nat) := by push_cast; ring
    have harg3 : (6:ℝ)*m=(6*m:Nat) := by push_cast; ring
    rw [gammaValue,harg0,harg1,harg2,harg3,F,F,F,F,F]
    have hR : (((30*m).factorial*m.factorial:Nat):ℝ) = ((den*j:Nat):ℝ) := by exact_mod_cast hj
    have hden : den≠0 := mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _)
    have hc : (den:ℝ)≠0 := by exact_mod_cast hden
    simp only [Nat.cast_mul] at hR
    rw [hR]
    have hcast : (den:ℝ)=((15*m).factorial:ℝ)*(10*m).factorial*(6*m).factorial := by
      dsimp [den]
      push_cast
      rfl
    rw [← hcast]
    field_simp
  · exact gamma_integrality_nonmultiple G H HP F k n hk hd
#print axioms A276100.gamma_integrality
end A276100

