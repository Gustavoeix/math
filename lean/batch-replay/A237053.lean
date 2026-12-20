import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Lean
namespace A237053

/-- The pairs (1+card S,sum S) of all subsets of {1,...,k}. -/
def forms : Nat → List (Nat × Nat)
  | 0 => [(1,0)]
  | k+1 => forms k ++ (forms k).map (fun (a,b) => (a+1,b+k+1))

theorem old_mem {k : Nat} {ab : Nat × Nat} (h : ab ∈ forms k) : ab ∈ forms (k+1) := by
  exact List.mem_append.mpr (Or.inl h)

theorem forms_mono {k l : Nat} (h : k ≤ l) : forms k ⊆ forms l := by
  induction h with
  | refl => exact fun _ h => h
  | step _ ih => exact fun _ h => old_mem (ih h)

theorem empty_mem (k : Nat) : (1,0) ∈ forms k :=
  forms_mono (Nat.zero_le k) (by simp [forms])

theorem singleton_mem {i k : Nat} (hi : 0 < i) (hk : i ≤ k) : (2,i) ∈ forms k := by
  apply forms_mono hk
  obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
  apply List.mem_append.mpr
  exact Or.inr (List.mem_map.mpr ⟨(1,0),empty_mem j, by simp⟩)

theorem pair_mem {i j k : Nat} (hi : 0 < i) (hij : i < j) (hjk : j ≤ k) :
    (3,i+j) ∈ forms k := by
  apply forms_mono hjk
  obtain ⟨l,rfl⟩ : ∃ l, j=l+1 := ⟨j-1,by omega⟩
  apply List.mem_append.mpr
  exact Or.inr (List.mem_map.mpr ⟨(2,i),singleton_mem hi (by omega),by simp [Nat.add_assoc]⟩)

theorem head_pos {k a b : Nat} (h : (a,b) ∈ forms k) : 0<a := by
  induction k generalizing a b with
  | zero => simp [forms] at h; omega
  | succ k ih =>
    simp only [forms,List.mem_append,List.mem_map] at h
    rcases h with h | ⟨⟨a',b'⟩,_,heq⟩
    · exact ih h
    · simp at heq
      omega

theorem coeff_one {k b : Nat} (h : (1,b) ∈ forms k) : b=0 := by
  induction k generalizing b with
  | zero => simpa [forms] using h
  | succ k ih =>
    simp only [forms,List.mem_append,List.mem_map] at h
    rcases h with h | ⟨⟨a,d⟩,hm,heq⟩
    · exact ih h
    · have hpos := head_pos hm
      simp at heq
      omega

theorem coeff_two {k b : Nat} (h : (2,b) ∈ forms k) : b≤k := by
  induction k generalizing b with
  | zero => simp [forms] at h
  | succ k ih =>
    simp only [forms,List.mem_append,List.mem_map] at h
    rcases h with h | ⟨⟨a,d⟩,hm,heq⟩
    · have := ih h; omega
    · simp at heq
      obtain ⟨ea, eb⟩ := heq
      have ea' : a=1 := by omega
      subst a
      have := coeff_one hm
      omega

theorem coeff_three {k b : Nat} (h : (3,b) ∈ forms k) : b+1≤2*k := by
  induction k generalizing b with
  | zero => simp [forms] at h
  | succ k ih =>
    simp only [forms,List.mem_append,List.mem_map] at h
    rcases h with h | ⟨⟨a,d⟩,hm,heq⟩
    · have := ih h; omega
    · simp at heq
      obtain ⟨ea, eb⟩ := heq
      have ea' : a=2 := by omega
      subst a
      have := coeff_two hm
      omega

/-- A new affine form with coefficient 2 or 3 and primitive intercept. -/
theorem target {k : Nat} (hk : 0<k) (h2 : k≠2) :
    ∃ A B : Nat,
      (A,B) ∈ forms k ∧ (A,B) ∉ forms (k-1) ∧
      ((A=2 ∧ B%2=1) ∨ (A=3 ∧ B%3≠0)) := by
  by_cases ho : k%2=1
  · refine ⟨2,k,singleton_mem hk (by omega),?_, Or.inl ⟨rfl,ho⟩⟩
    intro h
    have := coeff_two h
    omega
  · have h4 : 4≤k := by omega
    by_cases ht : (k+(k-1))%3≠0
    · refine ⟨3,k+(k-1),?_,?_,Or.inr ⟨rfl,ht⟩⟩
      · simpa [Nat.add_comm] using pair_mem (i:=k-1) (j:=k) (k:=k) (by omega) (by omega) (by omega)
      · intro h
        have := coeff_three h
        omega
    · have hr : (k+(k-2))%3≠0 := by omega
      refine ⟨3,k+(k-2),?_,?_,Or.inr ⟨rfl,hr⟩⟩
      · simpa [Nat.add_comm] using pair_mem (i:=k-2) (j:=k) (k:=k) (by omega) (by omega) (by omega)
      · intro h
        have := coeff_three h
        omega

def Hit (Prime : Nat → Prop) (n k : Nat) : Prop :=
  ∃ a b, (a,b) ∈ forms k ∧ Prime (a*n+b)

def Exact (Prime : Nat → Prop) (n k : Nat) : Prop :=
  Hit Prime n k ∧ ∀ j < k, ¬ Hit Prime n j

theorem exact_of_previous {Prime : Nat → Prop} {n k : Nat} (hk : 0<k)
    (yes : Hit Prime n k) (no : ¬ Hit Prime n (k-1)) : Exact Prime n k := by
  refine ⟨yes, ?_⟩
  intro j hj h
  apply no
  obtain ⟨a,b,hm,hp⟩ := h
  exact ⟨a,b,forms_mono (by omega : j ≤ k-1) hm,hp⟩

#print axioms target
#print axioms exact_of_previous


/-- Divisor formulation of primality, used in the pure-core certificates. -/
def IsPrime (n : Nat) : Prop := 2≤n ∧ ∀ d, d∣n → d=1 ∨ d=n

theorem not_prime_mul {a b : Nat} (ha : 2≤a) (hb : 2≤b) : ¬ IsPrime (a*b) := by
  intro hp
  have hlt : a < a*b := by
    simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1<b) (by omega : 0<a)
  have ha' := hp.2 a ⟨b,rfl⟩
  omega

theorem two_prime : IsPrime 2 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have h := Nat.le_of_dvd (by decide : 0<2) hd
  have h0 := Nat.mod_eq_zero_of_dvd hd
  by_cases hz : d=0
  · simp [hz] at h0
  · omega

theorem not_zero : ¬ IsPrime 0 := by intro h; have := h.1; omega
theorem not_one : ¬ IsPrime 1 := by intro h; have := h.1; omega

theorem exact_zero_iff (n : Nat) : Exact IsPrime n 0 ↔ IsPrime n := by
  have h : Hit IsPrime n 0 ↔ IsPrime n := by
    constructor
    · rintro ⟨a,b,hab,hp⟩
      simp [forms] at hab
      obtain ⟨rfl,rfl⟩ := hab
      simpa using hp
    · intro hp
      exact ⟨1,0, by simp [forms], by simpa using hp⟩
  unfold Exact
  simp [h]

theorem two_only_zero (n : Nat) : Exact IsPrime n 2 ↔ n=0 := by
  constructor
  · rintro ⟨⟨a,b,hab,hp⟩,hm⟩
    have labs : (a=1 ∧ b=0) ∨ (a=2 ∧ b=1) ∨ (a=2 ∧ b=2) ∨ (a=3 ∧ b=3) := by
      simpa [forms] using hab
    rcases labs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact False.elim (hm 1 (by decide) ⟨1,0,empty_mem 1,hp⟩)
    · exact False.elim (hm 1 (by decide) ⟨2,1,singleton_mem (by decide) (by decide),hp⟩)
    · by_cases hn : n=0
      · exact hn
      · have h := not_prime_mul (a:=2) (b:=n+1) (by decide) (by omega)
        exact False.elim (h (by simpa [Nat.mul_add] using hp))
    · by_cases hn : n=0
      · exact hn
      · have h := not_prime_mul (a:=3) (b:=n+1) (by decide) (by omega)
        exact False.elim (h (by simpa [Nat.mul_add] using hp))
  · rintro rfl
    apply exact_of_previous (by decide)
    · exact ⟨2,2,singleton_mem (by decide) (by decide),by simpa using two_prime⟩
    · rintro ⟨a,b,hab,hp⟩
      simp [forms] at hab
      rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact not_zero (by simpa using hp)
      · exact not_one (by simpa using hp)

/-- Interface of the arithmetic-progression elimination lemma. No extra axiom is declared. -/
def AffineSeparation (Prime : Nat → Prop) : Prop :=
  ∀ (A B : Nat) (L : List (Nat×Nat)),
    ((A=2 ∧ B%2=1) ∨ (A=3 ∧ B%3≠0)) →
    (A,B) ∉ L →
    (∀ a b, (a,b)∈L → 0<a) →
    ∀ bound : Nat, ∃ n>bound, Prime (A*n+B) ∧
      ∀ a b, (a,b)∈L → ¬ Prime (a*n+b)

theorem unbounded_positive_levels {Prime : Nat → Prop}
    (h : AffineSeparation Prime) (k bound : Nat) (hk : 0<k) (h2 : k≠2) :
    ∃ n>bound, Exact Prime n k := by
  obtain ⟨A,B,hm,hn,hAB⟩ := target hk h2
  obtain ⟨n,hn',hp,hnp⟩ := h A B (forms (k-1)) hAB hn (fun _ _ hm => head_pos hm) bound
  refine ⟨n,hn',exact_of_previous hk ⟨A,B,hm,hp⟩ ?_⟩
  rintro ⟨a,b,hab,hp'⟩
  exact hnp a b hab hp'

#print axioms two_only_zero
#print axioms unbounded_positive_levels



/-- Every increasing subset of the consecutive window gives exactly one affine
coefficient-intercept pair, and every listed pair comes from such a subset. -/
theorem forms_semantics (k a b : Nat) :
    (a,b) ∈ forms k ↔
      ∃ s : List Nat, s.Sublist (List.range' 1 k) ∧ a=s.length+1 ∧ b=s.sum := by
  induction k generalizing a b with
  | zero => simp [forms]
  | succ k ih =>
    rw [List.range'_1_concat, show 1+k=k+1 by omega]
    constructor
    · intro h
      simp only [forms,List.mem_append,List.mem_map] at h
      rcases h with h | ⟨⟨c,d⟩,hc,he⟩
      · obtain ⟨s,hs,ha,hb⟩ := (ih a b).mp h
        refine ⟨s, hs.trans ?_, ha,hb⟩
        exact List.sublist_append_left _ _
      · obtain ⟨s,hs,hc',hd'⟩ := (ih c d).mp hc
        have hm : (s ++ [k+1]).Sublist (List.range' 1 k ++ [k+1]) := hs.append (List.Sublist.refl _)
        simp at he
        refine ⟨s++[k+1],hm,?_ ,?_⟩
        · simp; omega
        · simp; omega
    · rintro ⟨s,hs,ha,hb⟩
      obtain ⟨u,v,hs',hu,hv⟩ := List.sublist_append_iff.mp hs
      rcases List.sublist_cons_iff.mp hv with hv | ⟨w,he,hw⟩
      · have h0 := List.sublist_nil.mp hv
        have hsu : s=u := by simpa [h0] using hs'
        rw [hsu] at ha hb
        exact old_mem ((ih a b).mpr ⟨u,hu,ha,hb⟩)
      · have h0 := List.sublist_nil.mp hw
        subst w
        have hsu : s=u++[k+1] := by rw [hs',he]
        rw [hsu] at ha hb
        apply List.mem_append.mpr
        apply Or.inr
        apply List.mem_map.mpr
        refine ⟨(u.length+1,u.sum),(ih _ _).mpr ⟨u,hu,rfl,rfl⟩,?_⟩
        simp
        constructor
        · simp at ha; omega
        · simp at hb; omega

#print axioms forms_semantics

theorem shifted_sum (n : Nat) (s : List Nat) :
    (s.map (fun i => n+i)).sum = s.length*n+s.sum := by
  induction s with
  | nil => simp
  | cons j s ih => simp [ih, Nat.succ_mul]; omega

theorem hit_window (Prime : Nat → Prop) (n k : Nat) :
    Hit Prime n k ↔ ∃ s : List Nat, s.Sublist (List.range' 1 k) ∧
       Prime (n+(s.map (fun i => n+i)).sum) := by
  constructor
  · rintro ⟨a,b,hab,hp⟩
    obtain ⟨s,hs,ha,hb⟩ := (forms_semantics k a b).mp hab
    refine ⟨s,hs,?_⟩
    have he : n+(s.map (fun i => n+i)).sum = a*n+b := by
      rw [shifted_sum,ha,hb,Nat.add_mul]
      simp
      omega
    rwa [he]
  · rintro ⟨s,hs,hp⟩
    refine ⟨s.length+1,s.sum,(forms_semantics _ _ _).mpr ⟨s,hs,rfl,rfl⟩,?_⟩
    have he : n+(s.map (fun i => n+i)).sum = (s.length+1)*n+s.sum := by
      rw [shifted_sum,Nat.add_mul]
      simp
      omega
    rwa [he] at hp

#print axioms hit_window

end A237053

namespace A237053

private theorem primitive {A B : Nat}
    (h : (A=2 ∧ B%2=1) ∨ (A=3 ∧ B%3≠0)) :
    0<A ∧ A.Coprime B := by
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact ⟨by decide, (Nat.prime_two.coprime_iff_not_dvd).mpr
       (by rw [Nat.dvd_iff_mod_eq_zero]; omega)⟩
  · exact ⟨by decide, (Nat.prime_three.coprime_iff_not_dvd).mpr
       (by simpa only [Nat.dvd_iff_mod_eq_zero] using h)⟩

/-- Force each nonparallel earlier form to have a prime divisor dividing Q. -/
private theorem force (A B : Nat) (L : List (Nat×Nat))
    (pos : ∀ a b, (a,b)∈L → 0<a) :
    ∃ N Q : Nat, 0<Q ∧ (A*N+B).Coprime Q ∧
      ∀ a b, (a,b)∈L → A*b≠a*B →
      ∃ s, s.Prime ∧ s∣Q ∧ s∣(a*N+b) := by
  induction L with
  | nil =>
    refine ⟨0,1,by decide,by simp,?_⟩
    simp
  | cons ab L ih =>
    obtain ⟨a,b⟩ := ab
    obtain ⟨N,Q,hQ,hN,hold⟩ := ih (fun a b hm => pos a b (List.mem_cons_of_mem _ hm))
    by_cases hdet : A*b=a*B
    · refine ⟨N,Q,hQ,hN,?_⟩
      intro c d hd hneq
      rcases List.mem_cons.mp hd with he|he
      · cases he
        exact (hneq hdet).elim
      · exact hold c d he hneq
    · have ha := pos a b (by simp)
      obtain ⟨s,hs,hsprime⟩ := Nat.exists_infinite_primes (max (max Q a) (max (A*b) (a*B))+1)
      have hsQ : Q<s := by omega
      have hsa : a<s := by omega
      have hs1 : A*b<s := by omega
      have hs2 : a*B<s := by omega
      have hs0 : 0<s := hsprime.pos
      let _ : NeZero s := ⟨by omega⟩
      have hco : Q.Coprime s := (Nat.coprime_of_lt_prime (by omega) hsQ hsprime).symm
      have haco : a.Coprime s := (Nat.coprime_of_lt_prime (by omega) hsa hsprime).symm
      obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime a s).mpr haco
      let c : ZMod s := -(b:ZMod s) * (↑(u⁻¹) : ZMod s)
      have hcancel : (a:ZMod s)*c+(b:ZMod s)=0 := by
        rw [← hu]
        dsimp [c]
        calc
          (u:ZMod s)*(-(b:ZMod s)*(↑(u⁻¹):ZMod s))+(b:ZMod s) =
              -(b:ZMod s)*((u:ZMod s)*(↑(u⁻¹):ZMod s))+(b:ZMod s) := by ring
          _ = 0 := by simp
      let R := Nat.chineseRemainder hco N c.val
      have hRN : (R:Nat) ≡ N [MOD Q] := R.prop.1
      have hRc : (R:Nat) ≡ c.val [MOD s] := R.prop.2
      have heq : ((R:Nat):ZMod s)=c := by
        exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hRc).trans (ZMod.natCast_zmod_val c)
      have hcancelR : (a:ZMod s)*((R:Nat):ZMod s)+(b:ZMod s)=0 := by
        rw [heq]; exact hcancel
      have hnewdvd : s∣a*(R:Nat)+b := (ZMod.natCast_eq_zero_iff _ _).mp (by
        simpa only [Nat.cast_add,Nat.cast_mul] using hcancelR)
      have hnot : ¬ s∣A*(R:Nat)+B := by
        intro h
        have hz : (A:ZMod s)*((R:Nat):ZMod s)+(B:ZMod s)=0 := by
          simpa only [Nat.cast_add,Nat.cast_mul] using (ZMod.natCast_eq_zero_iff _ _).mpr h
        have hdetz : (A:ZMod s)*(b:ZMod s)=(a:ZMod s)*(B:ZMod s) := by
          linear_combination (A:ZMod s)*hcancelR - (a:ZMod s)*hz
        have hmodeq : A*b ≡ a*B [MOD s] :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
            simpa only [Nat.cast_mul] using hdetz)
        have he := hmodeq.eq_of_lt_of_lt hs1 hs2
        exact hdet he
      have hcopQ : (A*(R:Nat)+B).Coprime Q := by
        change Nat.gcd (A*(R:Nat)+B) Q = 1
        rw [((hRN.mul_left A).add_right B).gcd_eq]
        exact hN
      have hcopS : (A*(R:Nat)+B).Coprime s :=
        ((hsprime.coprime_iff_not_dvd).mpr hnot).symm
      refine ⟨R,Q*s, Nat.mul_pos hQ hs0, Nat.coprime_mul_iff_right.mpr ⟨hcopQ,hcopS⟩, ?_⟩
      intro e f hmem hne
      rcases List.mem_cons.mp hmem with he|he
      · cases he
        exact ⟨s,hsprime,dvd_mul_left s Q,hnewdvd⟩
      · obtain ⟨w,hw1,hw2,hw3⟩ := hold e f he hne
        have hr := (hRN.mul_left e).add_right f
        exact ⟨w,hw1,dvd_trans hw2 (dvd_mul_right Q s),(hr.dvd_iff hw2).mpr hw3⟩

/-- Exact source interface of Mathlib's Nat.forall_exists_prime_gt_and_modEq. -/
def DirichletAP : Prop :=
  ∀ (n q a : Nat), q≠0 → a.Coprime q → ∃ p>n, p.Prime ∧ p ≡ a [MOD q]

theorem separation_from_Dirichlet (dir : DirichletAP) : AffineSeparation Nat.Prime := by
  intro A B L hAB hnew hPos bound
  obtain ⟨hA,hAB'⟩ := primitive hAB
  obtain ⟨N,Q,hQ,hN,hforce⟩ := force A B L hPos
  have hNA : (A*N+B).Coprime A :=
    (Nat.coprime_mul_left_add_left B A N).mpr hAB'.symm
  obtain ⟨P,hP,hPrime,hMod⟩ := dir (A*(N+Q+bound+1)+B) (A*Q) (A*N+B)
    (by positivity) (Nat.coprime_mul_iff_right.mpr ⟨hNA,hN⟩)
  have hPN : A*N+B ≤ P := by nlinarith
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hPN).mp hMod.symm
  let n := N+Q*t
  have hp : P=A*n+B := by
    have he : P=(A*N+B)+(A*Q)*t := by omega
    nlinarith [he, show n=N+Q*t by rfl]
  have hn : N+Q+bound+1 < n := by
    by_contra h
    have hh : A*n ≤ A*(N+Q+bound+1) := Nat.mul_le_mul_left _ (by omega)
    omega
  refine ⟨n,by omega,hp ▸ hPrime,?_⟩
  intro a b hab hprime
  by_cases hdet : A*b=a*B
  · have ha0 := hPos a b hab
    have hdiv : A∣a*B := hdet ▸ dvd_mul_right A b
    obtain ⟨v,hv⟩ := hAB'.dvd_of_dvd_mul_right hdiv
    have hbv : b=B*v := by
      have hh : A*b=A*(B*v) := by nlinarith
      exact Nat.eq_of_mul_eq_mul_left hA hh
    have hv2 : 2≤v := by
      by_cases hv0 : v=0
      · simp [hv0] at hv; omega
      · by_cases hv1 : v=1
        · simp [hv1] at hv hbv
          exact (hnew (by simpa [hv,hbv] using hab)).elim
        · omega
    have hF : a*n+b=(A*n+B)*v := by
      rw [hv,hbv]; ring
    have hD : A*n+B∣a*n+b := ⟨v,hF⟩
    have hd := hprime.eq_one_or_self_of_dvd _ hD
    have htwo := hPrime.two_le
    rw [hp] at htwo
    have hl : A*n+B < (A*n+B)*v := by
      simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1<v) (by omega : 0<A*n+B)
    omega
  · obtain ⟨s,hs,hsQ,hsN⟩ := hforce a b hab hdet
    have hcomp : a*n+b ≡ a*N+b [MOD Q] := by
      have he : a*n+b=a*N+b+Q*(a*t) := by dsimp [n]; ring
      rw [he]
      exact (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)).symm
    have hsD := (hcomp.dvd_iff hsQ).mpr hsN
    have hd := hprime.eq_one_or_self_of_dvd _ hsD
    have hsle := Nat.le_of_dvd hQ hsQ
    have ha := hPos a b hab
    have hs2 := hs.two_le
    have hlarge : n≤a*n+b := by nlinarith
    omega

theorem exact_levels_from_Dirichlet (dir : DirichletAP) (k bound : Nat)
    (hk : 0<k) (h2 : k≠2) :
    ∃ n>bound, Exact Nat.Prime n k :=
  unbounded_positive_levels (separation_from_Dirichlet dir) k bound hk h2

#print axioms force
#print axioms separation_from_Dirichlet
#print axioms exact_levels_from_Dirichlet

theorem dirichletAP : DirichletAP := by
  intro n q a hq h
  exact Nat.forall_exists_prime_gt_and_modEq n hq h

theorem exact_two_iff_zero (n : Nat) : Exact Nat.Prime n 2 ↔ n = 0 := by
  simpa only [Exact,Hit,IsPrime, ← Nat.prime_def] using two_only_zero n

theorem arbitrarilyLarge_exact (k bound : Nat) (hk : k≠2) :
    ∃ n>bound, Exact Nat.Prime n k := by
  by_cases hz : k=0
  · subst k
    obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (bound+1)
    refine ⟨p,by omega, ?_⟩
    exact ⟨⟨1,0,empty_mem 0,by simpa using hprime⟩, by omega⟩
  · exact exact_levels_from_Dirichlet dirichletAP k bound (by omega) hk

theorem infinite_exact (k : Nat) (hk : k≠2) : {n | Exact Nat.Prime n k}.Infinite :=
  Set.infinite_iff_exists_gt.mpr fun bound => by
    obtain ⟨n, hn, he⟩ := arbitrarilyLarge_exact k bound hk
    exact ⟨n, he, hn⟩

theorem total (n : Nat) : ∃ k, Exact Nat.Prime n k := by
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (2*n+1)
  have hs : ∃ k, Hit Nat.Prime n k := by
    refine ⟨p-2*n, 2, p-2*n, singleton_mem (by omega) (by omega), ?_⟩
    have he : 2*n+(p-2*n)=p := by omega
    rwa [he]
  classical
  exact ⟨Nat.find hs, Nat.find_spec hs, fun j hj => Nat.find_min hs hj⟩

#print axioms dirichletAP
#print axioms exact_two_iff_zero
#print axioms infinite_exact
#print axioms total

end A237053


