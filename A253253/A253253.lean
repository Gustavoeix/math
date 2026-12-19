import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorial.Basic

namespace A253253

def scale (n : Nat) : Nat :=
  if n < 10 then 10 else 10 * scale (n/10)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem scale_at (n d : Nat) (hlo : 10^d ≤ n) (hhi : n < 10^(d+1)) :
    scale n = 10^(d+1) := by
  induction d generalizing n with
  | zero =>
    have hn : n<10 := hhi
    rw [scale, if_pos hn]
    decide
  | succ d ih =>
    have h10 : 10 ≤ n := by
      have hb := Nat.pow_le_pow_right (n:=10) (by decide) (show 1 ≤ d+1 by omega)
      omega
    rw [scale, if_neg (by omega)]
    have hlo' : 10^d ≤ n/10 := (Nat.le_div_iff_mul_le (by decide : 0 < 10)).2
      (by simpa only [Nat.pow_succ] using hlo)
    have hhi' : n/10 < 10^(d+1) := (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2
      (by simpa only [Nat.pow_succ 10 (d+1)] using hhi)
    rw [ih _ hlo' hhi', Nat.pow_succ 10 (d+1), Nat.mul_comm]

theorem scale_low (n : Nat) : 10 ≤ scale n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n<10
    · rw [scale, if_pos hn]
    · rw [scale, if_neg hn]
      have H := ih (n/10) (Nat.div_lt_self (by omega) (by decide))
      omega

theorem scale_mono (a b : Nat) (hab : a≤b) : scale a ≤ scale b := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases ha : a<10
    · rw [scale, if_pos ha]
      exact scale_low b
    · have hb : ¬ b<10 := by omega
      have hs (n : Nat) (h : ¬n<10) : scale n = 10*scale (n/10) := by rw [scale,if_neg h]
      rw [hs a ha,hs b hb]
      apply Nat.mul_le_mul_left
      exact ih (b/10) (Nat.div_lt_self (by omega) (by decide)) (a/10) (Nat.div_le_div_right hab)

def concat (n : Nat) : Nat := n*scale (n+1)+(n+1)

theorem concat_pos (n : Nat) : concat n>0 := by unfold concat; omega

theorem concat_strict {a b : Nat} (hab : a<b) : concat a < concat b := by
  have H := Nat.mul_le_mul (show a≤b by omega) (scale_mono (a+1) (b+1) (by omega))
  unfold concat
  omega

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

def candidate (L : List Nat) (n u : Nat) : Prop := u ∣ concat (n+1) ∧ u∉L
instance (L : List Nat) (n u : Nat) : Decidable (candidate L n u) :=
  inferInstanceAs (Decidable (_ ∣ _ ∧ _∉_))

def chosen (L : List Nat) (n : Nat) : Nat := least (candidate L n) (concat (n+1))

def hist : Nat → List Nat
  | 0 => []
  | n+1 => chosen (hist n) n :: hist n

def term (n : Nat) : Nat := chosen (hist n) n

theorem all_bounded (n : Nat) : ∀ a∈hist n, a≤concat n := by
  induction n with
  | zero => simp [hist]
  | succ n ih =>
    intro a ha
    rw [hist] at ha
    rcases List.mem_cons.mp ha with h|h
    · subst a
      rcases least_cases (candidate (hist n) n) (concat (n+1)) with hh|hh
      · have hh' := hh.1
        unfold chosen
        omega
      · exact hh.2.1
    · exact Nat.le_trans (ih a h) (Nat.le_of_lt (concat_strict (by omega)))

theorem chosen_valid (n : Nat) :
    0<term n ∧ candidate (hist n) n (term n) ∧
      ∀ j, 0<j → candidate (hist n) n j → term n≤j := by
  let C := concat (n+1)
  have hc : candidate (hist n) n C := by
    refine ⟨Nat.dvd_refl _,?_⟩
    intro h
    have H := all_bounded n C h
    have H' : concat n < C := concat_strict (by omega)
    omega
  rcases least_cases (candidate (hist n) n) C with h | h
  · exact False.elim (h.2 C (concat_pos _) (by omega) hc)
  · refine ⟨h.1,h.2.2.1,?_⟩
    intro j hj hj'
    exact h.2.2.2 j hj (Nat.le_of_dvd (concat_pos _) hj'.1) hj'

theorem hist_step (n : Nat) : hist (n+1)=term n::hist n := rfl

theorem hist_mono {n m : Nat} (h : n≤m) : ∀ a∈hist n, a∈hist m := by
  induction m with
  | zero =>
    have he : n=0 := by omega
    simp [he,hist]
  | succ m ih =>
    intro a ha
    by_cases hm : n≤m
    · rw [hist_step]
      exact List.mem_cons.mpr (Or.inr (ih hm a ha))
    · have he : n=m+1 := by omega
      simpa only [he] using ha

theorem term_mem (n : Nat) : term n∈hist (n+1) := by rw [hist_step]; simp

theorem injective : Function.Injective term := by
  intro n m h
  by_cases hn : n<m
  · exact False.elim ((chosen_valid m).2.1.2
      (h ▸ hist_mono (show n+1≤m by omega) (term n) (term_mem n)))
  · by_cases hm : m<n
    · exact False.elim ((chosen_valid n).2.1.2
        (h.symm ▸ hist_mono (show m+1≤n by omega) (term m) (term_mem m)))
    · omega

theorem earlier_cutoff (m : Nat) (h : ∀ j, 0<j → j<m → ∃ i, term i=j) :
    ∃ N, ∀ j, 0<j → j<m → j∈hist N := by
  induction m with
  | zero => exact ⟨0, by intro j h₁ h₂; omega⟩
  | succ m ih =>
    obtain ⟨N,hN⟩ := ih (fun j hj hj' => h j hj (by omega))
    by_cases hm : 0<m
    · obtain ⟨i,hi⟩ := h m hm (by omega)
      refine ⟨max N (i+1),?_⟩
      intro j hj hj'
      by_cases hlt : j<m
      · exact hist_mono (Nat.le_max_left _ _) j (hN j hj hlt)
      · have he : j=m := by omega
        exact he.symm ▸ hi ▸ hist_mono (Nat.le_max_right _ _) (term i) (term_mem i)
    · exact ⟨N,by intro j hj hj'; omega⟩

theorem surjective_of_divisibility
    (late : ∀ m, 0<m → ∀ B, ∃ n, B≤n ∧ m∣concat (n+1)) :
    ∀ m, 0<m → ∃ n, term n=m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases h : ∃ n, term n=m
    · exact h
    · obtain ⟨N,hN⟩ := earlier_cutoff m (fun j hj hj' => ih j hj' hj)
      obtain ⟨n,hn,hd⟩ := late m hm N
      have hmissing : ∀ n, m∉hist n := by
        intro n
        induction n with
        | zero => simp [hist]
        | succ n ih =>
          rw [hist_step,List.mem_cons]
          exact fun hm => hm.elim (fun ht => h ⟨n,ht.symm⟩) ih
      have hp := chosen_valid n
      have hle := hp.2.2 m hm ⟨hd,hmissing n⟩
      have he : term n=m := by
        by_cases hs : term n<m
        · exact False.elim (hp.2.1.2 (hist_mono hn _ (hN _ hp.1 hs)))
        · omega
      exact ⟨n,he⟩

#print axioms A253253.surjective_of_divisibility



theorem coefficient_unit (m j : Nat) (hm : 0<m) (hj : 0<j) :
    Nat.Coprime (10^(m.factorial*j)+1) m := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hg
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hg
  have hd₁ := Nat.dvd_trans hd (Nat.gcd_dvd_left (10^(m.factorial*j)+1) m)
  have hd₂ := Nat.dvd_trans hd (Nat.gcd_dvd_right (10^(m.factorial*j)+1) m)
  have hk : 0<m.factorial*j := Nat.mul_pos (Nat.factorial_pos _) hj
  by_cases hp10 : p∣10
  · have hpow : p ∣ 10^(m.factorial*j) :=
      Nat.dvd_trans hp10 (by simpa using Nat.pow_dvd_pow 10 (show 1≤m.factorial*j by omega))
    have H := Nat.dvd_sub hd₁ hpow
    have hh : 10^(m.factorial*j)+1-10^(m.factorial*j)=1 := by omega
    rw [hh] at H
    exact hp.ne_one (Nat.dvd_one.mp H)
  · have hc : Nat.Coprime 10 p := ((hp.coprime_iff_not_dvd).2 hp10).symm
    have hp2 : 2<p := by
      have h := hp.two_le
      by_contra Nh
      have he : p=2 := by omega
      exact hp10 (he.symm ▸ (by decide : 2∣10))
    have hp_m : p ∣ m := hd₂
    have hpm := Nat.le_of_dvd hm hp_m
    obtain ⟨a, ha⟩ := Nat.dvd_factorial (show 0<p-1 by omega) (show p-1≤m by omega)
    have H : 10^(m.factorial*j) ≡ 1 [MOD p] := by
      have HH := (Nat.ModEq.pow_card_sub_one_eq_one hp hc).pow (a*j)
      rw [← Nat.pow_mul, Nat.one_pow, ← Nat.mul_assoc, ← ha] at HH
      exact HH
    have h := H.add_right 1
    have hz := Nat.mod_eq_zero_of_dvd hd₁
    have hr : (10^(m.factorial*j)+1)%p = 2%p := h
    rw [hz,Nat.mod_eq_of_lt hp2] at hr
    omega

theorem power_lower (d : Nat) : d+1≤10^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [Nat.pow_succ]
    omega

theorem late (m : Nat) (hm : 0<m) (B : Nat) : ∃ n, B≤n ∧ m∣concat (n+1) := by
  let j := B+m+2
  let k := m.factorial*j
  let L := 10^(k-1)
  have hj : 0<j := by dsimp [j]; omega
  have hk0 : 0<k := Nat.mul_pos (Nat.factorial_pos _) hj
  have hk : j≤k := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  have hL : k≤L := by
    have H := power_lower (k-1)
    omega
  let _ : NeZero m := ⟨by omega⟩
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime (10^k+1) (coefficient_unit m j hm hj)
  let δ := ((-(↑(u⁻¹) : ZMod m)) - (L:ZMod m)).val
  let N := L+δ
  have hδ : δ<m := ZMod.val_lt _
  have hNm : ((N:Nat):ZMod m)=-(↑(u⁻¹):ZMod m) := by
    dsimp [N,δ]
    rw [Nat.cast_add,ZMod.natCast_zmod_val]
    exact add_sub_cancel _ _
  have hM : m∣N*(10^k+1)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one,hNm,
      ← ZMod.coe_unitOfCoprime (10^k+1) (coefficient_unit m j hm hj)]
    change (-(↑(u⁻¹):ZMod m))*(↑u:ZMod m)+1=0
    rw [neg_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    simp
  have hLb : L≤N+1 := by dsimp [N]; omega
  have hh : N+1<10^k := by
    have he : k=(k-1)+1 := by omega
    have he' : 10^k = L*10 := by conv => lhs; rw [he,Nat.pow_succ]; rfl
    rw [he']
    dsimp [N]
    dsimp [j] at hk
    omega
  have hs : scale (N+1)=10^k := by
    have H := scale_at (N+1) (k-1) hLb (by simpa only [show k-1+1=k by omega] using hh)
    simpa only [show k-1+1=k by omega] using H
  have hconc : concat N=N*(10^k+1)+1 := by
    rw [concat,hs,Nat.mul_add,Nat.mul_one]
    omega
  have hn : N-1+1=N := by dsimp [N]; omega
  refine ⟨N-1,?_,?_⟩
  · dsimp [N,j] at *; omega
  · rw [hn,hconc]
    exact hM

/-- OEIS A253253, with term indexed from zero here, permutes the positive integers. -/
theorem article : Function.Injective term ∧ (∀ n, 0<term n) ∧ ∀ m, 0<m → ∃ n, term n=m :=
  ⟨injective,fun n => (chosen_valid n).1,surjective_of_divisibility late⟩

#print axioms A253253.article
end A253253

