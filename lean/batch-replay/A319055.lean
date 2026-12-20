import Lean

namespace A319055

def u (r : Nat) := if r = 0 then 6 else if r = 1 then 8 else 12
def v (r : Nat) := if r = 0 then 16 else if r = 1 then 24 else 36
def U (n : Nat) := u (n%3) * 3^(n/3)
def V (n : Nat) := v (n%3) * 3^(n/3)
def carry (i j : Nat) : Nat := if 3 ≤ i+j then 1 else 0

theorem u_table : ∀ i j : Fin 3, u i.val * u j.val ≤
    6 * u ((i.val+j.val)%3) * 3^(carry i.val j.val) := by decide +revert

theorem v_table : ∀ i j : Fin 3, v i.val * u j.val ≤
    6 * v ((i.val+j.val)%3) * 3^(carry i.val j.val) := by decide +revert

theorem U_mul (a b : Nat) : U a * U b ≤ 6 * U (a+b) := by
  let i : Fin 3 := ⟨a%3, by omega⟩
  let j : Fin 3 := ⟨b%3, by omega⟩
  have h := Nat.mul_le_mul_right (3^(a/3)*3^(b/3)) (u_table i j)
  dsimp [i,j] at h
  unfold U
  rw [Nat.add_div (by decide : 0<3), Nat.add_mod a b 3]
  change _ ≤ 6 * (u ((a%3+b%3)%3) * 3^(a/3+b/3+carry (a%3) (b%3)))
  simp only [Nat.pow_add]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h (Nat.le_of_eq (by ac_rfl)))

theorem V_mul (a b : Nat) : V a * U b ≤ 6 * V (a+b) := by
  let i : Fin 3 := ⟨a%3, by omega⟩
  let j : Fin 3 := ⟨b%3, by omega⟩
  have h := Nat.mul_le_mul_right (3^(a/3)*3^(b/3)) (v_table i j)
  dsimp [i,j] at h
  unfold U V
  rw [Nat.add_div (by decide : 0<3), Nat.add_mod a b 3]
  change _ ≤ 6 * (v ((a%3+b%3)%3) * 3^(a/3+b/3+carry (a%3) (b%3)))
  simp only [Nat.pow_add]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h (Nat.le_of_eq (by ac_rfl)))

theorem U_shift (k : Nat) : U (k+3) = 3 * U k := by
  have d : (k+3)/3=k/3+1 := by omega
  have m : (k+3)%3=k%3 := by omega
  rw [U,U,d,m,Nat.pow_succ]
  ac_rfl

theorem V_shift (k : Nat) : V (k+3) = 3 * V k := by
  have d : (k+3)/3=k/3+1 := by omega
  have m : (k+3)%3=k%3 := by omega
  rw [V,V,d,m,Nat.pow_succ]
  ac_rfl

theorem u_base : ∀ k : Fin 5, 6*k.val ≤ U k.val := by decide +revert
theorem v_base : ∀ k : Fin 7, k.val ≠ 3 → 18*k.val ≤ V k.val := by decide +revert

theorem U_bound (n : Nat) : 6*n ≤ U n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n<5
    · exact u_base ⟨n,hn⟩
    · have hs : n=(n-3)+3 := by omega
      have he := ih (n-3) (by omega)
      conv => rhs; rw [hs,U_shift]
      omega

theorem V_bound (n : Nat) (hn3 : n≠3) : 18*n ≤ V n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n<7
    · exact v_base ⟨n,hn⟩ hn3
    · have hs : n=(n-3)+3 := by omega
      have he := ih (n-3) (by omega) (by omega)
      conv => rhs; rw [hs,V_shift]
      omega

theorem prod_U (l : List Nat) : 6*l.prod ≤ U l.sum := by
  induction l with
  | nil => decide
  | cons a l ih =>
    rw [List.prod_cons,List.sum_cons]
    have h := Nat.le_trans (Nat.mul_le_mul (U_bound a) ih) (U_mul a l.sum)
    apply Nat.le_of_mul_le_mul_left (c:=6) _ (by decide)
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) h

theorem prod_V (l : List Nat) (hex : ∃ x, x∈l ∧ x≠3) : 18*l.prod ≤ V l.sum := by
  induction l with
  | nil => simp at hex
  | cons a l ih =>
    rw [List.prod_cons,List.sum_cons]
    rcases hex with ⟨x,hmem,hne⟩
    rcases List.mem_cons.mp hmem with he | hmem
    · subst x
      have h := Nat.le_trans (Nat.mul_le_mul (V_bound a hne) (prod_U l)) (V_mul a l.sum)
      apply Nat.le_of_mul_le_mul_left (c:=6) _ (by decide)
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) h
    · have h := Nat.le_trans (Nat.mul_le_mul (ih ⟨x,hmem,hne⟩) (U_bound a)) (V_mul l.sum a)
      apply Nat.le_of_mul_le_mul_left (c:=6) _ (by decide)
      rw [Nat.add_comm a l.sum]
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) h


def partGcd (l : List Nat) : Nat := l.foldr Nat.gcd 0
def countGcd (l : List Nat) : Nat := l.foldr (fun x d => Nat.gcd (l.count x) d) 0
def Primitive (l : List Nat) : Prop := partGcd l = 1
def Aperiodic (l : List Nat) : Prop := countGcd l = 1
def Positive (l : List Nat) : Prop := ∀ x∈l, 0 < x

theorem foldGcd_dvd (f : Nat → Nat) (l : List Nat) {a : Nat} (ha : a∈l) :
    l.foldr (fun x d => Nat.gcd (f x) d) 0 ∣ f a := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp ha with h | h
    · subst a
      exact Nat.gcd_dvd_left _ _
    · exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (ih h)

theorem primitive_of_two (l : List Nat) {a b : Nat} (ha : a∈l) (hb : b∈l)
    (hg : a.gcd b = 1) : Primitive l := by
  apply Nat.dvd_one.mp
  rw [← hg]
  exact Nat.dvd_gcd (foldGcd_dvd id l ha) (foldGcd_dvd id l hb)

theorem aperiodic_of_count_one (l : List Nat) {a : Nat} (ha : a∈l)
    (hc : l.count a = 1) : Aperiodic l := by
  apply Nat.dvd_one.mp
  rw [← hc]
  exact foldGcd_dvd (fun x => l.count x) l ha

theorem sum_rep (k : Nat) : (List.replicate k 3).sum = 3*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ,List.sum_cons,ih,Nat.mul_succ]; omega

theorem prod_rep (k : Nat) : (List.replicate k 3).prod = 3^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ,List.prod_cons,ih,Nat.pow_succ]; ac_rfl

theorem rep_of_all_three (l : List Nat) (h : ∀ x∈l, x=3) :
    l = List.replicate l.length 3 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons,List.replicate_succ]
    rw [← ht,ha]

theorem fold_rep_pos (f : Nat → Nat) (k : Nat) :
    (List.replicate (k+1) 3).foldr (fun x d => Nat.gcd (f x) d) 0 = f 3 := by
  induction k with
  | zero => simp [List.replicate_succ]
  | succ k ih => rw [List.replicate_succ,List.foldr_cons,ih,Nat.gcd_self]

theorem not_all_three (l : List Nat) (hn : 8 ≤ l.sum)
    (ha : Aperiodic l ∨ Primitive l) : ∃ x, x∈l ∧ x≠3 := by
  by_cases hex : ∃ x, x∈l ∧ x≠3
  · exact hex
  · have hall : ∀ x∈l, x=3 := by
      intro x hx
      by_cases he : x=3
      · exact he
      · exact False.elim (hex ⟨x,hx,he⟩)
    obtain ⟨k,hk⟩ : ∃ k, l = List.replicate k 3 := ⟨l.length,rep_of_all_three l hall⟩
    subst l
    rw [sum_rep] at hn
    cases k with
    | zero => omega
    | succ k =>
      rcases ha with hp | hp
      · unfold Aperiodic countGcd at hp
        rw [fold_rep_pos, List.count_replicate] at hp
        simp at hp
        omega
      · unfold Primitive partGcd at hp
        change (List.replicate (k+1) 3).foldr (fun x d => Nat.gcd (id x) d) 0 = 1 at hp
        rw [fold_rep_pos] at hp
        contradiction

def value (n : Nat) : Nat :=
  if n%3=0 then 8*3^(n/3-2) else if n%3=1 then 4*3^(n/3-1) else 2*3^(n/3)

theorem scale0 (n : Nat) (hn : 8 ≤ n) (h0 : n%3=0) : V n = 18 * value n := by
  have he : n/3=(n/3-2)+2 := by omega
  have hpow : 3^(n/3) = 3^(n/3-2)*9 := by conv => lhs; rw [he,Nat.pow_add]; rfl
  simp only [V, v, value, h0, if_true]
  omega

theorem scale1 (n : Nat) (hn : 8 ≤ n) (h1 : n%3=1) : U n = 6 * value n := by
  have he : n/3=(n/3-1)+1 := by omega
  have hpow : 3^(n/3) = 3^(n/3-1)*3 := by conv => lhs; rw [he,Nat.pow_add]; rfl
  simp only [U, u, value, h1, if_true, if_false, Nat.one_ne_zero]
  omega

theorem scale2 (n : Nat) (h0 : n%3≠0) (h1 : n%3≠1) : U n = 6 * value n := by
  simp only [U, u, value, h0, h1, if_false]
  omega

theorem upper (l : List Nat) (hn : 8 ≤ l.sum)
    (ha : Aperiodic l ∨ Primitive l) : l.prod ≤ value l.sum := by
  by_cases h0 : l.sum%3=0
  · have h := prod_V l (not_all_three l hn ha)
    rw [scale0 l.sum hn h0] at h
    omega
  · have h := prod_U l
    by_cases h1 : l.sum%3=1
    · rw [scale1 l.sum hn h1] at h
      omega
    · rw [scale2 l.sum h0 h1] at h
      omega

theorem witness0 (n : Nat) (hn : 8 ≤ n) (h0 : n%3=0) :
    ∃ l : List Nat, Positive l ∧ l.sum=n ∧ l.prod=value n ∧ Aperiodic l ∧ Primitive l := by
  let k := n/3-2
  let l := 2::4::List.replicate k 3
  refine ⟨l, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [l,List.mem_cons,List.mem_replicate] at hx
    rcases hx with hx|hx|⟨_,hx⟩ <;> omega
  · simp only [l,List.sum_cons,sum_rep]
    dsimp [k]
    omega
  · simp only [l,List.prod_cons,prod_rep,value,h0,if_true,k]
    omega
  · apply aperiodic_of_count_one l (a:=2) (by simp [l])
    simp [l,List.count_replicate]
  · have h3 : 3∈l := by simp [l,List.mem_replicate,k]; omega
    exact primitive_of_two l (a:=2) (b:=3) (by simp [l]) h3 (by decide)

theorem witness1 (n : Nat) (hn : 8 ≤ n) (h1 : n%3=1) :
    ∃ l : List Nat, Positive l ∧ l.sum=n ∧ l.prod=value n ∧ Aperiodic l ∧ Primitive l := by
  let k := n/3-1
  let l := 4::List.replicate k 3
  refine ⟨l, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [l,List.mem_cons,List.mem_replicate] at hx
    rcases hx with hx|⟨_,hx⟩ <;> omega
  · simp only [l,List.sum_cons,sum_rep]
    dsimp [k]
    omega
  · simp only [l,List.prod_cons,prod_rep,value,h1,Nat.one_ne_zero,if_false,if_true,k]
  · apply aperiodic_of_count_one l (a:=4) (by simp [l])
    simp [l,List.count_replicate]
  · have h3 : 3∈l := by simp [l,List.mem_replicate,k]; omega
    exact primitive_of_two l (a:=4) (b:=3) (by simp [l]) h3 (by decide)

theorem witness2 (n : Nat) (hn : 8 ≤ n) (h0 : n%3≠0) (h1 : n%3≠1) :
    ∃ l : List Nat, Positive l ∧ l.sum=n ∧ l.prod=value n ∧ Aperiodic l ∧ Primitive l := by
  let k := n/3
  let l := 2::List.replicate k 3
  refine ⟨l, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [l,List.mem_cons,List.mem_replicate] at hx
    rcases hx with hx|⟨_,hx⟩ <;> omega
  · simp only [l,List.sum_cons,sum_rep]
    dsimp [k]
    omega
  · simp only [l,List.prod_cons,prod_rep,value,h0,h1,if_false,k]
  · apply aperiodic_of_count_one l (a:=2) (by simp [l])
    simp [l,List.count_replicate]
  · have h3 : 3∈l := by simp [l,List.mem_replicate,k]; omega
    exact primitive_of_two l (a:=2) (b:=3) (by simp [l]) h3 (by decide)

def IsMaximum (n : Nat) (C : List Nat → Prop) (M : Nat) : Prop :=
  (∃ l : List Nat, Positive l ∧ l.sum = n ∧ C l ∧ l.prod = M) ∧
  (∀ l : List Nat, Positive l → l.sum = n → C l → l.prod ≤ M)

/-- The same closed form is the maximum under both conditions, for all n≥8.
    Lists represent partitions; order does not change any defining quantity. -/
theorem article (n : Nat) (hn : 8 ≤ n) :
    IsMaximum n Aperiodic (value n) ∧ IsMaximum n Primitive (value n) := by
  have hw : ∃ l : List Nat, Positive l ∧ l.sum=n ∧ l.prod=value n ∧ Aperiodic l ∧ Primitive l := by
    by_cases h0 : n%3=0
    · exact witness0 n hn h0
    · by_cases h1 : n%3=1
      · exact witness1 n hn h1
      · exact witness2 n hn h0 h1
  obtain ⟨l,hp,hs,hm,ha,hpr⟩ := hw
  refine ⟨⟨⟨l,hp,hs,ha,hm⟩,?_⟩,⟨⟨l,hp,hs,hpr,hm⟩,?_⟩⟩
  · intro w _ hs hw
    rw [← hs] at hn ⊢
    exact upper w hn (Or.inl hw)
  · intro w _ hs hw
    rw [← hs] at hn ⊢
    exact upper w hn (Or.inr hw)

#print axioms A319055.article
end A319055
