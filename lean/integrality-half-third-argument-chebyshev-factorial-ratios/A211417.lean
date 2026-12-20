import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Algebra.GCDMonoid.Finset

namespace A211417

def supported (k : Nat) : Prop := k=2 ∨ k=3 ∨ k=5
def weight (s : Nat) : Int := Int.ofNat (s+s/30) - Int.ofNat (s/2+s/3+s/5)

theorem periodic (s : Nat) : weight s = weight (s%30) := by
  have h₂ : s/2=15*(s/30)+(s%30)/2 := by omega
  have h₃ : s/3=10*(s/30)+(s%30)/3 := by omega
  have h₅ : s/5=6*(s/30)+(s%30)/5 := by omega
  have h₃₀ : (s%30)/30=0 := by omega
  unfold weight
  simp only [Int.ofNat_eq_natCast, Int.natCast_add]
  omega

theorem table : ∀ s : Fin 30, weight s.val = 0 ∨ weight s.val = 1 := by decide +revert

theorem weight_nonneg (s : Nat) : 0 ≤ weight s := by
  rw [periodic]
  have hh := table ⟨s%30, by omega⟩
  change weight (s%30) = 0 ∨ weight (s%30)=1 at hh
  omega

theorem coeff (k : Nat) (hk : supported k) : (30/k)*k=30 ∧ 0<30/k ∧ k>0 := by
  rcases hk with rfl|rfl|rfl <;> decide

theorem weight_hit (k u : Nat) (hk : supported k) (hu : u%k ≠ 0) :
    weight ((30/k)*u-1) = 1 := by
  have table₂ : ∀ s : Fin 30, s.val = 14 → weight s.val=1 := by decide +revert
  have table₃ : ∀ s : Fin 30, s.val = 9 ∨ s.val=19 → weight s.val=1 := by decide +revert
  have table₅ : ∀ s : Fin 30, s.val = 5 ∨ s.val=11 ∨ s.val=17 ∨ s.val=23 → weight s.val=1 := by
    decide +revert
  rw [periodic]
  rcases hk with rfl|rfl|rfl
  · change weight ((15*u-1)%30)=1
    exact table₂ ⟨(15*u-1)%30,by omega⟩ (by change (15*u-1)%30=14; omega)
  · change weight ((10*u-1)%30)=1
    exact table₃ ⟨(10*u-1)%30,by omega⟩ (by change (10*u-1)%30=9 ∨ (10*u-1)%30=19; omega)
  · change weight ((6*u-1)%30)=1
    exact table₅ ⟨(6*u-1)%30,by omega⟩ (by
      change (6*u-1)%30=5 ∨ (6*u-1)%30=11 ∨ (6*u-1)%30=17 ∨ (6*u-1)%30=23
      omega)

theorem div_layer_identity (n q : Nat) : weight ((30*n)/q) =
    Int.ofNat ((30*n)/q+n/q) - Int.ofNat ((15*n)/q+(10*n)/q+(6*n)/q) := by
  have div_id (c d : Nat) (hd : d>0) (h : d*c=30) :
      (30*n)/q/d = (c*n)/q := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm q d]
    conv => lhs; rw [← h,Nat.mul_assoc]
    exact Nat.mul_div_mul_left _ _ hd
  unfold weight
  rw [div_id 15 2 (by decide) (by decide), div_id 10 3 (by decide) (by decide),
      div_id 6 5 (by decide) (by decide), div_id 1 30 (by decide) (by decide), Nat.one_mul]

theorem large_hit (k n r q i : Nat) (hk : supported k) (hi₀ : 0<i) (hi : i ≤ r)
    (hc : Nat.Coprime i k) (hq : (30/k)*r < q) (hd : q ∣ k*n+i) :
    weight ((30*n)/q) = 1 := by
  let c := 30/k
  obtain ⟨hck,hcpos,hkpos⟩ := coeff k hk
  change c*k=30 at hck
  change c>0 at hcpos
  change c*r<q at hq
  obtain ⟨u,hu⟩ := hd
  have hupos : 0<u := by
    cases u with
    | zero => simp at hu; omega
    | succ => omega
  have hcop : Nat.Coprime (k*n+i) k := by
    change (k*n+i).gcd k=1
    rw [Nat.add_comm, Nat.gcd_add_mul_left_left]
    exact hc
  rw [hu] at hcop
  have huc : Nat.Coprime u k := (Nat.coprime_mul_iff_left.mp hcop).2
  have humod : u%k ≠ 0 := by
    intro hs
    have hku := Nat.dvd_of_mod_eq_zero hs
    have hkk := Nat.dvd_gcd hku (Nat.dvd_refl k)
    rw [huc.gcd_eq_one] at hkk
    have h := Nat.dvd_one.mp hkk
    rcases hk with h'|h'|h' <;> omega
  have hsum : 30*n + c*i = (c*u)*q := by
    rw [← hck,Nat.mul_assoc,← Nat.mul_add,hu]
    ac_rfl
  have hb : c*i < q := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c hi) hq
  have hbp : c*i > 0 := Nat.mul_pos hcpos hi₀
  have hcu : 0<c*u := Nat.mul_pos hcpos hupos
  have hmod : (30*n)/q = c*u-1 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.sub_mul,Nat.one_mul]
      omega
    · rw [show c*u-1+1=c*u by omega]
      omega
  rw [hmod]
  exact weight_hit k u hk humod



def shiftIndices (k r : Nat) : List Nat := (List.range' 1 r).filter (fun i => decide (Nat.Coprime i k))
def layerList (k r n q : Nat) : List Nat :=
  (shiftIndices k r).filter (fun i => decide (q ∣ k*n+i))
def layerCount (k r n q : Nat) : Nat := (layerList k r n q).length

theorem layer_mem {k r n q i : Nat} (hi : i∈layerList k r n q) :
    0<i ∧ i≤r ∧ Nat.Coprime i k ∧ q ∣ k*n+i := by
  obtain ⟨hb,hd⟩ := List.mem_filter.mp hi
  obtain ⟨hc,ha⟩ := List.mem_filter.mp hb
  obtain ⟨j,hj,he⟩ := List.mem_range'.mp hc
  refine ⟨?_,?_,of_decide_eq_true ha,of_decide_eq_true hd⟩ <;> omega

theorem layer_unique {k r n q i j : Nat} (hiq : q>r)
    (hi : i∈layerList k r n q) (hj : j∈layerList k r n q) : i=j := by
  obtain ⟨hi₀,hi₁,_,hi⟩ := layer_mem hi
  obtain ⟨hj₀,hj₁,_,hj⟩ := layer_mem hj
  have hsub₁ : (k*n+i)-(k*n+j)=i-j := by omega
  have hsub₂ : (k*n+j)-(k*n+i)=j-i := by omega
  have h₁ := Nat.dvd_sub hi hj
  have h₂ := Nat.dvd_sub hj hi
  rw [hsub₁] at h₁
  rw [hsub₂] at h₂
  by_cases h : i<j
  · have hq := Nat.le_of_dvd (show 0<j-i by omega) h₂
    omega
  · by_cases h' : j<i
    · have hq := Nat.le_of_dvd (show 0<i-j by omega) h₁
      omega
    · omega

theorem large_layer_small_count (k r n q : Nat) (hq : r < q) : layerCount k r n q ≤ 1 := by
  have hnd : (layerList k r n q).Nodup := by
    unfold layerList shiftIndices
    exact List.filter_sublist.nodup (List.filter_sublist.nodup (List.nodup_range' 1))
  unfold layerCount
  generalize he : layerList k r n q = l
  rw [he] at hnd
  cases l with
  | nil => decide
  | cons i l =>
    cases l with
    | nil => simp
    | cons j l =>
      have hi : i∈layerList k r n q := by rw [he]; simp
      have hj : j∈layerList k r n q := by rw [he]; simp
      have eq := layer_unique hq hi hj
      subst j
      exact False.elim ((List.nodup_cons.mp hnd).1 (by simp))

theorem layer_bound (k r n q : Nat) (hk : supported k) (hq0 : 0<q) :
    layerCount k r n q + ((15*n)/q+(10*n)/q+(6*n)/q) ≤
      (30*n)/q+n/q + r*((30/k*r)/q) := by
  have hf := weight_nonneg ((30*n)/q)
  rw [div_layer_identity] at hf
  simp only [Int.ofNat_eq_natCast,Int.natCast_add] at hf
  by_cases hq : (30/k)*r < q
  · have hq' : r<q := Nat.lt_of_le_of_lt
      (Nat.le_mul_of_pos_left _ (coeff k hk).2.1) hq
    have hsmall := large_layer_small_count k r n q hq'
    by_cases h0 : layerCount k r n q = 0
    · omega
    · obtain ⟨i,hi⟩ : ∃ i, i∈layerList k r n q := by
        unfold layerCount at h0
        generalize he : layerList k r n q = l at *
        cases l with
        | nil => exact False.elim (h0 rfl)
        | cons i l => exact ⟨i, by simp⟩
      obtain ⟨h₁,h₂,h₃,h₄⟩ := layer_mem hi
      have hh := large_hit k n r q i hk h₁ h₂ h₃ hq h₄
      rw [div_layer_identity] at hh
      simp only [Int.ofNat_eq_natCast, Int.natCast_add] at hh
      omega
  · have hb : layerCount k r n q ≤ r := by
      unfold layerCount layerList shiftIndices
      exact Nat.le_trans (List.length_filter_le _ _)
        (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range'))
    have hp : 1 ≤ ((30/k)*r)/q := Nat.div_pos (by omega) hq0
    have hr := Nat.mul_le_mul_left r hp
    omega

def sumOver (l : List Nat) (f : Nat → Nat) : Nat := (l.map f).sum

theorem summed_layer_bound (k r n : Nat) (l : List Nat)
    (hk : supported k) (hl : ∀ q∈l, 0<q) :
    sumOver l (layerCount k r n) +
        sumOver l (fun q => (15*n)/q) + sumOver l (fun q => (10*n)/q) +
        sumOver l (fun q => (6*n)/q) ≤
      sumOver l (fun q => (30*n)/q) + sumOver l (fun q => n/q) +
        r*sumOver l (fun q => ((30/k)*r)/q) := by
  induction l with
  | nil => simp [sumOver]
  | cons q l ih =>
    have hq := hl q (by simp)
    have h := layer_bound k r n q hk hq
    have htail := ih (fun x hx => hl x (by simp [hx]))
    simp only [sumOver,List.map_cons,List.sum_cons,Nat.mul_add]
    unfold sumOver at htail
    omega

#print axioms A211417.summed_layer_bound


open Finset
open scoped BigOperators

def shiftSet (k r : Nat) : Finset Nat := (Finset.Icc 1 r).filter (fun i => Nat.Coprime i k)
def shiftProd (k r n : Nat) : Nat := ∏ i ∈ shiftSet k r, (k*n+i)
def numer (n : Nat) : Nat := (30*n).factorial*n.factorial
def denom (n : Nat) : Nat := (15*n).factorial*(10*n).factorial*(6*n).factorial
def seq (n : Nat) : Nat := numer n / denom n
def constant (k r : Nat) : Nat := ((30/k*r).factorial)^r

theorem shift_nonzero {k r n i : Nat} (hi : i∈shiftSet k r) : k*n+i ≠ 0 := by
  have hr := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
  omega

theorem layerCount_card (k r n q : Nat) :
    layerCount k r n q = ((shiftSet k r).filter (fun i => q ∣ k*n+i)).card := by
  have hnd : (layerList k r n q).Nodup := by
    unfold layerList shiftIndices
    exact List.filter_sublist.nodup (List.filter_sublist.nodup (List.nodup_range' 1))
  unfold layerCount
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp only [List.mem_toFinset,shiftSet,Finset.mem_filter,Finset.mem_Icc]
  constructor
  · intro hi
    obtain ⟨h₁,h₂,h₃,h₄⟩ := layer_mem hi
    exact ⟨⟨⟨by omega,h₂⟩,h₃⟩,h₄⟩
  · rintro ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩
    unfold layerList shiftIndices
    simp only [List.mem_filter,List.mem_range',decide_eq_true_eq]
    exact ⟨⟨⟨i-1,by omega,by omega⟩,h₃⟩,h₄⟩

theorem finset_bound (k r n p b : Nat) (hk : supported k) (hp : p.Prime) :
    (∑ e ∈ Ico 1 b, layerCount k r n (p^e)) +
      ((∑ e ∈ Ico 1 b, (15*n)/(p^e)) +
       (∑ e ∈ Ico 1 b, (10*n)/(p^e)) +
       (∑ e ∈ Ico 1 b, (6*n)/(p^e))) ≤
    ((∑ e ∈ Ico 1 b, (30*n)/(p^e))+(∑ e ∈ Ico 1 b, n/(p^e))) +
      r*(∑ e ∈ Ico 1 b, (30/k*r)/(p^e)) := by
  have H := Finset.sum_le_sum (s:=Ico 1 b) (fun e _ => layer_bound k r n (p^e) hk (Nat.pow_pos hp.pos))
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using H

theorem shift_factorization (k r n p b : Nat) (hp : p.Prime) (hb : k*n+r<b) :
    (shiftProd k r n).factorization p = ∑ e ∈ Ico 1 b, layerCount k r n (p^e) := by
  unfold shiftProd
  rw [Nat.factorization_prod_apply (fun _ hi => shift_nonzero hi)]
  have hfac (i : Nat) (hi : i∈shiftSet k r) :
      (k*n+i).factorization p = ∑ e ∈ Ico 1 b, if p^e ∣ k*n+i then 1 else 0 := by
    have hi' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
    have hib : Nat.log p (k*n+i) < b :=
      Nat.lt_of_le_of_lt (Nat.log_le_self p _) (by omega)
    rw [Nat.factorization_eq_card_pow_dvd_of_lt hp
        (Nat.pos_of_ne_zero (shift_nonzero hi)) (Nat.lt_pow_of_log_lt hp.one_lt hib)]
    exact Finset.card_filter _ _
  calc
    _ = ∑ i ∈ shiftSet k r, ∑ e ∈ Ico 1 b, if p^e ∣ k*n+i then 1 else 0 :=
      Finset.sum_congr rfl hfac
    _ = ∑ e ∈ Ico 1 b, ∑ i ∈ shiftSet k r, if p^e ∣ k*n+i then 1 else 0 := Finset.sum_comm
    _ = _ := by simp only [layerCount_card, Finset.card_filter]

theorem numer_pos (n : Nat) : 0<numer n := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
theorem denom_pos (n : Nat) : 0<denom n :=
  Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)

theorem factorization_numer (n p b : Nat) (hp : p.Prime) (hb : 30*n < b) :
    (numer n).factorization p =
      (∑ e ∈ Ico 1 b, (30*n)/(p^e))+(∑ e ∈ Ico 1 b, n/(p^e)) := by
  rw [numer, Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
      Finsupp.add_apply,
      Nat.factorization_factorial hp (Nat.lt_of_le_of_lt (Nat.log_le_self _ _) hb),
      Nat.factorization_factorial hp (b:=b) (Nat.lt_of_le_of_lt (Nat.log_le_self _ _) (by omega))]

theorem factorization_denom (n p b : Nat) (hp : p.Prime) (hb : 30*n < b) :
    (denom n).factorization p =
      (∑ e ∈ Ico 1 b, (15*n)/(p^e)) +
      (∑ e ∈ Ico 1 b, (10*n)/(p^e)) +
      (∑ e ∈ Ico 1 b, (6*n)/(p^e)) := by
  rw [denom, Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
        (Nat.factorial_ne_zero _), Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
  simp only [Finsupp.add_apply]
  rw [Nat.factorization_factorial hp (b:=b) (Nat.lt_of_le_of_lt (Nat.log_le_self _ _) (by omega)),
      Nat.factorization_factorial hp (b:=b) (Nat.lt_of_le_of_lt (Nat.log_le_self _ _) (by omega)),
      Nat.factorization_factorial hp (b:=b) (Nat.lt_of_le_of_lt (Nat.log_le_self _ _) (by omega))]

theorem constant_ne_zero (k r : Nat) : constant k r ≠ 0 :=
  pow_ne_zero _ (Nat.factorial_ne_zero _)

theorem factorization_constant (k r p b : Nat) (hp : p.Prime) (hb : 30/k*r < b) :
    (constant k r).factorization p = r*(∑ e ∈ Ico 1 b, (30/k*r)/(p^e)) := by
  rw [constant, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_factorial hp (b:=b) (Nat.lt_of_le_of_lt (Nat.log_le_self _ _) hb)]

theorem numerator_dvd (n : Nat) : denom n ∣ numer n := by
  apply (Nat.factorization_le_iff_dvd (denom_pos n).ne' (numer_pos n).ne').mp
  rw [Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · let b := 30*n+1
    have H := finset_bound 2 0 n p b (Or.inl rfl) hp
    have hb : 30*n<b := by dsimp [b]; omega
    rw [factorization_numer n p b hp hb, factorization_denom n p b hp hb]
    simp only [Nat.zero_mul, Nat.add_zero] at H
    omega
  · simp only [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.le_refl]

theorem product_dvd (k r n : Nat) (hk : supported k) :
    shiftProd k r n * denom n ∣ constant k r * numer n := by
  have hs : shiftProd k r n ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ h => shift_nonzero h)
  apply (Nat.factorization_le_iff_dvd (mul_ne_zero hs (denom_pos n).ne')
    (mul_ne_zero (constant_ne_zero k r) (numer_pos n).ne')).mp
  rw [Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · let b := 30*n+(k*n+r)+(30/k*r)+1
    have H := finset_bound k r n p b hk hp
    have hb₁ : 30*n<b := by dsimp [b]; omega
    have hb₂ : k*n+r<b := by dsimp [b]; omega
    have hb₃ : 30/k*r<b := by dsimp [b]; omega
    rw [Nat.factorization_mul hs (denom_pos n).ne',
      Nat.factorization_mul (constant_ne_zero k r) (numer_pos n).ne', Finsupp.add_apply,Finsupp.add_apply,
      shift_factorization k r n p b hp hb₂, factorization_numer n p b hp hb₁,
      factorization_denom n p b hp hb₁, factorization_constant k r p b hp hb₃]
    omega
  · simp only [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.le_refl]

theorem article (k r : Nat) (hk : supported k) :
    ∃ C : Nat, 0<C ∧ ∀ n : Nat, shiftProd k r n ∣ C * seq n := by
  refine ⟨constant k r,Nat.pos_of_ne_zero (constant_ne_zero k r),?_⟩
  intro n
  have HH := product_dvd k r n hk
  have hq : denom n * seq n = numer n := Nat.mul_div_cancel' (numerator_dvd n)
  rw [← hq] at HH
  apply Nat.dvd_of_mul_dvd_mul_left (denom_pos n)
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using HH

#print axioms A211417.article



/-- The manuscript's sharper coefficient: (lcm(1,...,30r/k))^r. -/
def baseLcm (B : Nat) : Nat := (Icc 1 B).lcm id
def lcmConstant (k r : Nat) : Nat := (baseLcm (30/k*r))^r

theorem baseLcm_ne_zero (B : Nat) : baseLcm B ≠ 0 := by
  apply Finset.lcm_ne_zero_iff.mpr
  intro i hi
  have h := (Finset.mem_Icc.mp hi).1
  change i ≠ 0
  omega

theorem lcmConstant_ne_zero (k r : Nat) : lcmConstant k r ≠ 0 :=
  pow_ne_zero _ (baseLcm_ne_zero _)

theorem layer_sharp (k r n q : Nat) (hk : supported k) (hq0 : 0<q) :
    layerCount k r n q + ((15*n)/q+(10*n)/q+(6*n)/q) ≤
      (30*n)/q+n/q + (if q≤30/k*r then r else 0) := by
  by_cases hq : (30/k)*r < q
  · have H := layer_bound k r n q hk hq0
    rw [Nat.div_eq_of_lt hq, Nat.mul_zero] at H
    rw [if_neg (by omega)]
    exact H
  · have hf := weight_nonneg ((30*n)/q)
    rw [div_layer_identity] at hf
    simp only [Int.ofNat_eq_natCast, Int.natCast_add] at hf
    have hb : layerCount k r n q ≤ r := by
      unfold layerCount layerList shiftIndices
      exact Nat.le_trans (List.length_filter_le _ _)
        (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range'))
    rw [if_pos (by omega)]
    omega

theorem exact_lcm_budget (k r p b : Nat) (hp : p.Prime) :
    (∑ e ∈ Ico 1 b, (if p^e≤30/k*r then r else 0)) ≤ (lcmConstant k r).factorization p := by
  let B := 30/k*r
  have H : {e ∈ Ico 1 b | p^e≤B} ⊆ Icc 1 ((baseLcm B).factorization p) := by
    intro e he
    have hlo := (Finset.mem_Ico.mp (Finset.mem_filter.mp he).1).1
    have hhi := (Finset.mem_filter.mp he).2
    have hd : p^e ∣ baseLcm B := Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr
      ⟨Nat.one_le_pow _ _ hp.pos,hhi⟩)
    exact Finset.mem_Icc.mpr ⟨hlo,(hp.pow_dvd_iff_le_factorization (baseLcm_ne_zero B)).mp hd⟩
  have Hcard := Finset.card_le_card H
  rw [Nat.card_Icc, Nat.add_sub_cancel] at Hcard
  have HS :
      (∑ e ∈ Ico 1 b, (if p^e≤30/k*r then r else 0)) =
        r*({e ∈ Ico 1 b | p^e≤B}.card) := by
    rw [Finset.card_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    dsimp [B]
    split <;> simp
  rw [HS,lcmConstant,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  exact Nat.mul_le_mul_left r Hcard

theorem product_dvd_exact (k r n : Nat) (hk : supported k) :
    shiftProd k r n * denom n ∣ lcmConstant k r * numer n := by
  have hs : shiftProd k r n ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ h => shift_nonzero h)
  apply (Nat.factorization_le_iff_dvd (mul_ne_zero hs (denom_pos n).ne')
    (mul_ne_zero (lcmConstant_ne_zero k r) (numer_pos n).ne')).mp
  rw [Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · let b := 30*n+(k*n+r)+1
    have hb₁ : 30*n<b := by dsimp [b]; omega
    have hb₂ : k*n+r<b := by dsimp [b]; omega
    have H := Finset.sum_le_sum (s:=Ico 1 b)
      (fun e _ => layer_sharp k r n (p^e) hk (Nat.pow_pos hp.pos))
    simp only [Finset.sum_add_distrib] at H
    have H' := exact_lcm_budget k r p b hp
    rw [Nat.factorization_mul hs (denom_pos n).ne',
      Nat.factorization_mul (lcmConstant_ne_zero k r) (numer_pos n).ne', Finsupp.add_apply,Finsupp.add_apply,
      shift_factorization k r n p b hp hb₂, factorization_numer n p b hp hb₁,
      factorization_denom n p b hp hb₁]
    omega
  · simp only [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.le_refl]

theorem article_exact (k r n : Nat) (hk : supported k) :
    shiftProd k r n ∣ lcmConstant k r * seq n := by
  have HH := product_dvd_exact k r n hk
  have hq : denom n * seq n = numer n := Nat.mul_div_cancel' (numerator_dvd n)
  rw [← hq] at HH
  apply Nat.dvd_of_mul_dvd_mul_left (denom_pos n)
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using HH

#print axioms A211417.article_exact
#print axioms A211417.numerator_dvd
end A211417
