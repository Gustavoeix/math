import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorial.Basic

namespace A253253General

section Base

variable (b : Nat) (hb : 2≤b)

def scale (proofB : 2≤b) (n : Nat) : Nat :=
  if n < b then b else b * scale proofB (n/b)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

local notation "scl" => scale b hb

theorem scale_at (n d : Nat) (hlo : b^d ≤ n) (hhi : n < b^(d+1)) :
    scl n = b^(d+1) := by
  induction d generalizing n with
  | zero =>
    have hn : n<b := by simpa using hhi
    rw [scale, if_pos hn, Nat.zero_add,Nat.pow_one]
  | succ d ih =>
    have H := Nat.pow_le_pow_right (n:=b) (by omega) (show 1≤d+1 by omega)
    have h10 : b≤n := Nat.le_trans (by simpa only [Nat.pow_one] using H) hlo
    rw [scale, if_neg (by omega)]
    have hlo' : b^d≤n/b := (Nat.le_div_iff_mul_le (by omega : 0<b)).2
      (by simpa only [Nat.pow_succ] using hlo)
    have hhi' : n/b<b^(d+1) := (Nat.div_lt_iff_lt_mul (by omega : 0<b)).2
      (by simpa only [Nat.pow_succ b (d+1)] using hhi)
    rw [ih _ hlo' hhi', Nat.pow_succ b (d+1), Nat.mul_comm]

theorem scale_low (n : Nat) : b ≤ scl n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n<b
    · rw [scale, if_pos hn]
    · rw [scale, if_neg hn]
      have H := ih (n/b) (Nat.div_lt_self (by omega) (by omega))
      exact Nat.le_mul_of_pos_right _ (by omega)

theorem scale_mono (a d : Nat) (had : a≤d) : scl a ≤ scl d := by
  induction d using Nat.strongRecOn generalizing a with
  | ind d ih =>
    by_cases ha : a<b
    · rw [scale, if_pos ha]
      exact scale_low b hb d
    · have hd : ¬d<b := by omega
      have hs (n : Nat) (h : ¬ n<b) : scl n=b*scl (n/b) := by rw [scale,if_neg h]
      rw [hs a ha,hs d hd]
      exact Nat.mul_le_mul_left _ (ih (d/b) (Nat.div_lt_self (by omega) (by omega))
        (a/b) (Nat.div_le_div_right had))

variable (h : Nat)

def concat (n : Nat) : Nat := n*scl (n+h)+(n+h)

theorem concat_pos_index (n : Nat) : 0<concat b hb h (n+1) := by unfold concat; omega
theorem concat_strict {a d : Nat} (had : a<d) : concat b hb h a<concat b hb h d := by
  have H := Nat.mul_le_mul (show a≤d by omega) (scale_mono b hb (a+h) (d+h) (by omega))
  unfold concat
  omega

end Base

def least (P : Nat→Prop) [DecidablePred P] : Nat → Nat
  | 0 => 0
  | n+1 => let w := least P n
           if w=0 then (if P (n+1) then n+1 else 0) else w

theorem least_cases (P : Nat→Prop) [DecidablePred P] (n : Nat) :
    (least P n=0 ∧ ∀ j, 0<j → j≤n → ¬P j) ∨
    (0<least P n ∧ least P n≤n ∧ P (least P n) ∧
     ∀ j, 0<j → j≤n → P j → least P n≤j) := by
  induction n with
  | zero => exact Or.inl ⟨rfl, by intro j h₁ h₂; omega⟩
  | succ n ih =>
    rw [least]
    rcases ih with ⟨h0,hnone⟩|⟨h0,hbound,hgood,hmin⟩
    · rw [h0, if_pos rfl]
      by_cases h : P (n+1)
      · rw [if_pos h]
        right
        refine ⟨by omega,by omega,h,?_⟩
        intro j hj hj' hp
        by_cases k : j≤n
        · exact False.elim (hnone j hj k hp)
        · omega
      · rw [if_neg h]
        left
        refine ⟨rfl,?_⟩
        intro j hj hj'
        by_cases k : j≤n
        · exact hnone j hj k
        · have eq : j=n+1 := by omega
          simpa only [eq] using h
    · rw [if_neg (by omega)]
      right
      refine ⟨h0,by omega,hgood,?_⟩
      intro j hj hj' hp
      by_cases k : j≤n
      · exact hmin j hj k hp
      · omega


section Greed
variable (C : Nat→Nat)
def candidate (L : List Nat) (n u : Nat) : Prop := u ∣ C (n+1) ∧ u∉L
instance (L : List Nat) (n u : Nat) : Decidable (candidate C L n u) :=
  inferInstanceAs (Decidable (_ ∣ _ ∧ _∉_))

def chosen (L : List Nat) (n : Nat) : Nat := least (candidate C L n) (C (n+1))

def hist : Nat → List Nat
  | 0 => []
  | n+1 => chosen C (hist n) n :: hist n

def term (n : Nat) : Nat := chosen C (hist C n) n


local notation "Cand" => candidate C
local notation "Chosen" => chosen C
local notation "Hist" => hist C
local notation "Term" => term C
variable (Hpos : ∀ n, 0<C (n+1)) (Hstrict : ∀ {a d}, a<d → C a<C d)

include Hstrict in
theorem all_bounded (n : Nat) : ∀ a∈Hist n, a≤C n := by
  induction n with
  | zero => simp [hist]
  | succ n ih =>
    intro a ha
    rw [hist] at ha
    rcases List.mem_cons.mp ha with h|h
    · subst a
      rcases least_cases (Cand (Hist n) n) (C (n+1)) with hh|hh
      · have hh' := hh.1
        unfold chosen
        omega
      · exact hh.2.1
    · exact Nat.le_trans (ih a h) (Nat.le_of_lt (Hstrict (by omega)))

include Hpos Hstrict in
theorem Chosen_valid (n : Nat) :
    0<Term n ∧ Cand (Hist n) n (Term n) ∧
      ∀ j, 0<j → Cand (Hist n) n j → Term n≤j := by
  let c := C (n+1)
  have hc : Cand (Hist n) n c := by
    refine ⟨Nat.dvd_refl _,?_⟩
    intro h
    have H := all_bounded C Hstrict n c h
    have H' : C n < c := Hstrict (by omega)
    omega
  rcases least_cases (Cand (Hist n) n) c with h | h
  · exact False.elim (h.2 c (Hpos _) (by omega) hc)
  · refine ⟨h.1,h.2.2.1,?_⟩
    intro j hj hj'
    exact h.2.2.2 j hj (Nat.le_of_dvd (Hpos _) hj'.1) hj'

theorem Hist_step (n : Nat) : Hist (n+1)=Term n::Hist n := rfl

theorem Hist_mono {n m : Nat} (h : n≤m) : ∀ a∈Hist n, a∈Hist m := by
  induction m with
  | zero =>
    have he : n=0 := by omega
    simp [he,hist]
  | succ m ih =>
    intro a ha
    by_cases hm : n≤m
    · rw [Hist_step C]
      exact List.mem_cons.mpr (Or.inr (ih hm a ha))
    · have he : n=m+1 := by omega
      simpa only [he] using ha

theorem Term_mem (n : Nat) : Term n∈Hist (n+1) := by rw [Hist_step C]; simp

include Hpos Hstrict in
theorem injective : Function.Injective Term := by
  intro n m h
  by_cases hn : n<m
  · exact False.elim ((Chosen_valid C Hpos Hstrict m).2.1.2
      (h ▸ Hist_mono C (show n+1≤m by omega) (Term n) (Term_mem C n)))
  · by_cases hm : m<n
    · exact False.elim ((Chosen_valid C Hpos Hstrict n).2.1.2
        (h.symm ▸ Hist_mono C (show m+1≤n by omega) (Term m) (Term_mem C m)))
    · omega

theorem earlier_cutoff (m : Nat) (h : ∀ j, 0<j → j<m → ∃ i, Term i=j) :
    ∃ N, ∀ j, 0<j → j<m → j∈Hist N := by
  induction m with
  | zero => exact ⟨0, by intro j h₁ h₂; omega⟩
  | succ m ih =>
    obtain ⟨N,hN⟩ := ih (fun j hj hj' => h j hj (by omega))
    by_cases hm : 0<m
    · obtain ⟨i,hi⟩ := h m hm (by omega)
      refine ⟨max N (i+1),?_⟩
      intro j hj hj'
      by_cases hlt : j<m
      · exact Hist_mono C (Nat.le_max_left _ _) j (hN j hj hlt)
      · have he : j=m := by omega
        exact he.symm ▸ hi ▸ Hist_mono C (Nat.le_max_right _ _) (Term i) (Term_mem C i)
    · exact ⟨N,by intro j hj hj'; omega⟩

include Hpos Hstrict in
theorem surjective_of_divisibility
    (late : ∀ m, 0<m → ∀ B, ∃ n, B≤n ∧ m∣C (n+1)) :
    ∀ m, 0<m → ∃ n, Term n=m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases h : ∃ n, Term n=m
    · exact h
    · obtain ⟨N,hN⟩ := earlier_cutoff C m (fun j hj hj' => ih j hj' hj)
      obtain ⟨n,hn,hd⟩ := late m hm N
      have hmissing : ∀ n, m∉Hist n := by
        intro n
        induction n with
        | zero => simp [hist]
        | succ n ih =>
          rw [Hist_step C,List.mem_cons]
          exact fun hm => hm.elim (fun ht => h ⟨n,ht.symm⟩) ih
      have hp := Chosen_valid C Hpos Hstrict n
      have hle := hp.2.2 m hm ⟨hd,hmissing n⟩
      have he : Term n=m := by
        by_cases hs : Term n<m
        · exact False.elim (hp.2.1.2 (Hist_mono C hn _ (hN _ hp.1 hs)))
        · omega
      exact ⟨n,he⟩


end Greed
section Arithmetic

theorem no_odd_prime (b m j p : Nat) (hm : 0<m) (hj : 0<j) (hp : p.Prime)
    (hd₁ : p∣b^(m.factorial*j)+1) (hd₂ : p∣m) : p=2 := by
  have hk : 0<m.factorial*j := Nat.mul_pos (Nat.factorial_pos _) hj
  by_cases hpb : p∣b
  · have hpow : p ∣ b^(m.factorial*j) :=
      Nat.dvd_trans hpb (by simpa using Nat.pow_dvd_pow b (show 1≤m.factorial*j by omega))
    have H := Nat.dvd_sub hd₁ hpow
    have hh : b^(m.factorial*j)+1-b^(m.factorial*j)=1 := by omega
    rw [hh] at H
    exact False.elim (hp.ne_one (Nat.dvd_one.mp H))
  · have hc : Nat.Coprime b p := ((hp.coprime_iff_not_dvd).2 hpb).symm
    have hpm := Nat.le_of_dvd hm hd₂
    obtain ⟨a,ha⟩ := Nat.dvd_factorial (show 0<p-1 by have H:=hp.two_le; omega)
      (show p-1≤m by omega)
    have HH := (Nat.ModEq.pow_card_sub_one_eq_one hp hc).pow (a*j)
    rw [← Nat.pow_mul, Nat.one_pow, ← Nat.mul_assoc, ← ha] at HH
    have h := HH.add_right 1
    have hz := Nat.mod_eq_zero_of_dvd hd₁
    have hr : (b^(m.factorial*j)+1)%p = 2%p := h
    have H : p∣2 := Nat.dvd_of_mod_eq_zero (hr.symm.trans hz)
    have hh := Nat.le_of_dvd (by decide : 0<2) H
    have ht := hp.two_le
    omega

theorem gcd_dvd_two (b m j : Nat) (hm : 0<m) (hj : 0<j) (hje : 2∣j) :
    (b^(m.factorial*j)+1).gcd m ∣ 2 := by
  let k := m.factorial*j
  let d := (b^k+1).gcd m
  have hdp : 0<d := Nat.gcd_pos_of_pos_right _ hm
  have hleft : d∣b^k+1 := Nat.gcd_dvd_left _ _
  have hright : d∣m := Nat.gcd_dvd_right _ _
  have hpe (p : Nat) (hp : p.Prime) (hd : p∣d) : p=2 :=
    no_odd_prime b m j p hm hj hp (Nat.dvd_trans hd hleft) (Nat.dvd_trans hd hright)
  have hn4 : ¬4 ∣ b^k+1 := by
    have hk : 0<k := Nat.mul_pos (Nat.factorial_pos _) hj
    obtain ⟨a,ha⟩ : 2∣k := Nat.dvd_mul_left_of_dvd hje _
    have ha0 : 0<a := by omega
    intro hh
    have hz := Nat.mod_eq_zero_of_dvd hh
    have hh' : b^2 % 4 = 0 ∨ b^2%4=1 := by
      rw [Nat.pow_two,Nat.mul_mod b b 4]
      have h : b%4=0 ∨ b%4=1 ∨ b%4=2 ∨ b%4=3 := by omega
      rcases h with h|h|h|h <;> rw [h] <;> decide
    have Hcast : b^2 ≡ (b^2%4) [MOD 4] := (Nat.mod_modEq _ _).symm
    have H := (Hcast.pow a).add_right 1
    rw [← Nat.pow_mul,← ha] at H
    change (b^k+1)%4 = ((b^2%4)^a+1)%4 at H
    rw [hz] at H
    rcases hh' with e|e
    · rw [e, Nat.zero_pow (by omega)] at H
      omega
    · rw [e,Nat.one_pow] at H
      omega
  change d∣2
  by_cases hone : d=1
  · rw [hone]; decide
  · obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hone
    have h := hpe p hp hpd
    subst p
    obtain ⟨e,he⟩ := hpd
    by_cases he1 : e=1
    · rw [he,he1]
    · obtain ⟨q,hq,hqe⟩ := Nat.exists_prime_and_dvd he1
      have hq' := hpe q hq (he ▸ Nat.dvd_mul_left_of_dvd hqe 2)
      subst q
      obtain ⟨g,hg⟩ := hqe
      exact False.elim (hn4 (Nat.dvd_trans ⟨g,by rw [he,hg]; omega⟩ hleft))

theorem gcd_dvd_h (b m j h : Nat) (hm : 0<m) (hj : 0<j) (hje : 2∣j)
    (hpar : 2∣b ∨ 2∣h) : (b^(m.factorial*j)+1).gcd m ∣ h := by
  rcases hpar with hB|hH
  · have hg := gcd_dvd_two b m j hm hj hje
    have h0 : (b^(m.factorial*j)+1).gcd m=1 := by
      rcases Nat.prime_two.eq_one_or_self_of_dvd _ hg with H|H
      · exact H
      · have H₁ := Nat.gcd_dvd_left (b^(m.factorial*j)+1) m
        rw [H] at H₁
        have H₂ : 2 ∣ b^(m.factorial*j) := Nat.dvd_trans hB (by
          simpa using Nat.pow_dvd_pow b (show 1≤m.factorial*j from Nat.mul_pos (Nat.factorial_pos _) hj))
        have H₃ := Nat.dvd_sub H₁ H₂
        have he : b^(m.factorial*j)+1-b^(m.factorial*j)=1 := by omega
        rw [he] at H₃
        exact False.elim (by omega)
    rw [h0]; exact Nat.one_dvd _
  · exact Nat.dvd_trans (gcd_dvd_two b m j hm hj hje) hH

theorem linear_class (A m h L : Nat) (hm : 0<m) (hD : A.gcd m ∣ h) :
    ∃ δ<m, m∣(L+δ)*A+h := by
  let d := A.gcd m
  let a := A/d
  let t := m/d
  let c := h/d
  have hd0 : 0<d := Nat.gcd_pos_of_pos_right _ hm
  have hdA : d∣A := Nat.gcd_dvd_left _ _
  have hdm : d∣m := Nat.gcd_dvd_right _ _
  have ht : 0<t := Nat.div_pos (Nat.le_of_dvd hm hdm) hd0
  have htt : t≤m := Nat.div_le_self _ _
  have hca : Nat.Coprime a t := Nat.coprime_div_gcd_div_gcd hd0
  let _ : NeZero t := ⟨by omega⟩
  let u : (ZMod t)ˣ := ZMod.unitOfCoprime a hca
  let δ := ((-(c:ZMod t)*(↑(u⁻¹):ZMod t))-(L:ZMod t)).val
  have hδ : δ<t := ZMod.val_lt _
  refine ⟨δ,by omega,?_⟩
  have hL : (((L+δ):Nat):ZMod t) = -(c:ZMod t)*(↑(u⁻¹):ZMod t) := by
    rw [Nat.cast_add]
    change (L:ZMod t)+((( -(c:ZMod t)*(↑(u⁻¹):ZMod t))-(L:ZMod t)).val:ZMod t)=_
    rw [ZMod.natCast_zmod_val]
    exact add_sub_cancel _ _
  have H : t∣(L+δ)*a+c := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add,Nat.cast_mul,hL, ← ZMod.coe_unitOfCoprime a hca]
    change (-(c:ZMod t)* (↑(u⁻¹):ZMod t))*(↑u:ZMod t)+(c:ZMod t)=0
    rw [mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,mul_one,neg_add_cancel]
  have HH := Nat.mul_dvd_mul_left d H
  rw [Nat.mul_add, Nat.mul_left_comm d (L+δ) a,
    show d*a=A from Nat.mul_div_cancel' hdA,
    show d*t=m from Nat.mul_div_cancel' hdm,
    show d*c=h from Nat.mul_div_cancel' hD] at HH
  exact HH

end Arithmetic


section Main
variable (b : Nat) (hb : 2≤b) (h : Nat)

include hb in
theorem pow_lower (d : Nat) : d+1≤b^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ]
    have H := Nat.mul_le_mul_left (b^d) hb
    omega

theorem late (hpar : 2∣b ∨ 2∣h) (m : Nat) (hm : 0<m) (B : Nat) :
    ∃ n, B≤n ∧ m∣concat b hb h (n+1) := by
  let j := 2*(B+m+h+2)
  let k := m.factorial*j
  let L := b^(k-1)
  have hj : 0<j := by dsimp [j]; omega
  have hje : 2∣j := ⟨B+m+h+2,rfl⟩
  have hk0 : 0<k := Nat.mul_pos (Nat.factorial_pos _) hj
  have hk : j≤k := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  have hL : k≤L := by
    have H := pow_lower b hb (k-1)
    omega
  have hD := gcd_dvd_h b m j h hm hj hje hpar
  obtain ⟨δ,hδ,hN⟩ := linear_class (b^k+1) m h L hm hD
  let N := L+δ
  have hb0 : L≤N+h := by dsimp [N]; omega
  have Hk : k-1+1=k := by omega
  have hh : N+h<b^k := by
    have he' : b^k = L*b := by conv => lhs; rw [← Hk,Nat.pow_succ]; rfl
    rw [he']
    have H2 := Nat.mul_le_mul_left L hb
    dsimp [N]
    dsimp [j] at hk
    omega
  have hs : scale b hb (N+h)=b^k := by
    have H := scale_at b hb (N+h) (k-1) hb0 (by simpa only [Hk] using hh)
    simpa only [Hk] using H
  have hconc : concat b hb h N=N*(b^k+1)+h := by
    rw [concat,hs,Nat.mul_add,Nat.mul_one]
    omega
  have hn : N-1+1=N := by dsimp [N]; omega
  refine ⟨N-1,?_,?_⟩
  · dsimp [N,j] at *; omega
  · rw [hn,hconc]
    exact hN

theorem scale_mod_two (n : Nat) (hob : b%2=1) : (scale b hb n)%2=1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n<b
    · rw [scale,if_pos hn,hob]
    · rw [scale,if_neg hn,Nat.mul_mod b _ 2,hob,
        ih (n/b) (Nat.div_lt_self (by omega) (by omega))]

theorem odd_obstruction (hnB : ¬2∣b) (hnh : ¬2∣h) (n : Nat) :
    ¬ 2∣concat b hb h n := by
  have hB : b%2=1 := by
    by_cases H : b%2=0
    · exact False.elim (hnB (Nat.dvd_of_mod_eq_zero H))
    · omega
  have H := scale_mod_two b hb (n+h) hB
  have K : 2∣scale b hb (n+h)+1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod _ 1 2,H]
  have he : concat b hb h n=n*(scale b hb (n+h)+1)+h := by
    rw [concat,Nat.mul_add,Nat.mul_one]
    omega
  intro hc
  rw [he] at hc
  have hf := Nat.dvd_sub hc (Nat.dvd_mul_left_of_dvd K n)
  exact hnh (by simpa using hf)

theorem parity_surjectivity :
    (∀ m, 0<m → ∃ n, term (concat b hb h) n=m) ↔ (2∣b ∨ 2∣h) := by
  constructor
  · intro H
    by_cases he : 2∣b ∨ 2∣h
    · exact he
    · obtain ⟨n,hn⟩ := H 2 (by decide)
      have hp := Chosen_valid (concat b hb h) (concat_pos_index b hb h)
        (concat_strict b hb h) n
      have hv := hp.2.1.1
      rw [hn] at hv
      exact False.elim (odd_obstruction b hb h (fun hB => he (Or.inl hB))
        (fun hH => he (Or.inr hH)) (n+1) hv)
  · intro he
    exact surjective_of_divisibility (concat b hb h) (concat_pos_index b hb h)
      (concat_strict b hb h) (late b hb h he)

theorem article :
    Function.Injective (term (concat b hb h)) ∧
    (∀ n, 0<term (concat b hb h) n) ∧
    ((∀ m, 0<m → ∃ n, term (concat b hb h) n=m) ↔ (2∣b ∨ 2∣h)) :=
  ⟨injective (concat b hb h) (concat_pos_index b hb h) (concat_strict b hb h),
   fun n => (Chosen_valid (concat b hb h) (concat_pos_index b hb h)
     (concat_strict b hb h) n).1,
   parity_surjectivity b hb h⟩
#print axioms A253253General.article
end Main
end A253253General

