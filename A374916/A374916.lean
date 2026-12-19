import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Finset.Max
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.NormNum
namespace A374916

def Disjoint (S : Nat → Nat → Prop) (u v : Nat) : Prop :=
  ∀ p, S p u → ¬ S p v

def Cut (P : Nat → Prop) (S : Nat → Nat → Prop) (q u v w : Nat) : Prop :=
  ∀ p, (P p ∧ p ≤ q) ↔ S p u ∨ S p v ∨ S p w

def Good (P : Nat → Prop) (S : Nat → Nat → Prop) (u v w : Nat) : Prop :=
  0 < w ∧ Disjoint S w u ∧ Disjoint S w v ∧ ∃ q, Cut P S q u v w

structure Arithmetic (P : Nat → Prop) (S : Nat → Nat → Prop) where
  support_prime : ∀ {p x}, S p x → P p
  prime_min : ∀ {p}, P p → 2 ≤ p
  support_nonempty : ∀ {x}, 1 < x → ∃ p, S p x
  fill_uniform : ∀ {q}, P q → ∃ B, ∀ u v,
    (∀ p, S p u → p < q) → (∀ p, S p v → p < q) →
    ∃ w, 0 < w ∧ w ≤ B ∧ Disjoint S w u ∧ Disjoint S w v ∧
      Cut P S q u v w ∧ S q w
  trim : ∀ {q w}, 0 < w → (∃ p, q < p ∧ S p w) →
    ∃ t, 0 < t ∧ t < w ∧ ∀ p, S p t ↔ S p w ∧ p ≤ q

structure Greedy (P : Nat → Prop) (S : Nat → Nat → Prop) (a : Nat → Nat) where
  pos : ∀ n, 0 < a n
  inj : ∀ {i j}, a i = a j → i = j
  neighbors : ∀ n, Disjoint S (a n) (a (n+1))
  seed_support : ∀ i p, i < 3 → S p (a i) → p ≤ 3
  seed_cut : Cut P S 3 (a 0) (a 1) (a 2)
  good : ∀ n, Good P S (a n) (a (n+1)) (a (n+2))
  smallest : ∀ n w, Good P S (a n) (a (n+1)) w →
    (∀ i, i < n+2 → a i ≠ w) → a (n+2) ≤ w

private theorem exists_first {R : Nat → Prop} (h : ∃ n, R n) :
    ∃ n, R n ∧ ∀ j, j < n → ¬ R j := by
  classical
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hsmall : ∃ j, j < n ∧ R j
    · obtain ⟨j, hj, hj'⟩ := hsmall
      exact ih j hj hj'
    · exact ⟨n, hn, fun j hj hj' => hsmall ⟨j, hj, hj'⟩⟩

private theorem no_bounded_injective {a : Nat → Nat} (inj : ∀ {i j}, a i = a j → i = j)
    (B : Nat) (h : ∀ i, a i ≤ B) : False := by
  let r := List.range (B+2)
  have hn : (r.map a).Nodup := by
    unfold List.Nodup
    exact List.Pairwise.map a (fun i j hh hij => hh (inj hij)) (List.nodup_range (n := B+2))
  have hsub : r.map a ⊆ List.range (B+1) := by
    intro k hk
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk
    exact List.mem_range.mpr (by have := h i; omega)
  have hbad := hn.length_le_of_subset hsub
  simp [r] at hbad

theorem prime_support_unbounded {P S a} (A : Arithmetic P S) (G : Greedy P S a)
    {q : Nat} (hq : P q) : ∃ i p, q ≤ p ∧ S p (a i) := by
  classical
  by_cases h : ∃ i p, q ≤ p ∧ S p (a i)
  · exact h
  exfalso
  have hl : ∀ i p, S p (a i) → p < q := by
    intro i p hp
    exact Nat.lt_of_not_ge (fun hge => h ⟨i,p,hge,hp⟩)
  obtain ⟨B, hf⟩ := A.fill_uniform hq
  have hb (n : Nat) : a (n+2) ≤ B := by
    obtain ⟨w, hw, hwB, h1, h2, hc, hqw⟩ := hf (a n) (a (n+1)) (hl n) (hl (n+1))
    apply Nat.le_trans (G.smallest n w ⟨hw, h1, h2, q, hc⟩ ?_) hwB
    intro i _ heq
    have hqi : S q (a i) := heq ▸ hqw
    exact Nat.lt_irrefl q (hl i q hqi)
  apply no_bounded_injective G.inj (max B (max (a 0) (a 1)))
  intro i
  cases i with
  | zero => omega
  | succ i =>
    cases i with
    | zero => exact Nat.le_trans (Nat.le_max_right (a 0) (a 1)) (Nat.le_max_right B _)
    | succ i => exact Nat.le_trans (hb i) (Nat.le_max_left _ _)

theorem first_cut {P S a} (A : Arithmetic P S) (G : Greedy P S a)
    {q : Nat} (hq : P q) (hq3 : 3 < q) :
    ∃ n, (∃ p, q ≤ p ∧ S p (a (n+2))) ∧
      (∀ i, i < n+2 → ∀ p, S p (a i) → p < q) ∧
      Cut P S q (a n) (a (n+1)) (a (n+2)) := by
  obtain ⟨j, ⟨p, hqp, hp⟩, hfirst⟩ := exists_first (prime_support_unbounded A G hq)
  have j3 : 3 ≤ j := by
    by_cases h : j < 3
    · have hp3 := G.seed_support j p h hp
      omega
    · omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j by omega)
  have he : j = n+2 := by omega
  rw [he] at hp hfirst
  have hearly (i : Nat) (hi : i < n+2) (p : Nat) (hp' : S p (a i)) : p < q := by
    exact Nat.lt_of_not_ge (fun hh => hfirst i hi ⟨p, hh, hp'⟩)
  refine ⟨n, ⟨p,hqp,hp⟩, hearly, ?_⟩
  obtain ⟨hw, hu, hv, m, hc⟩ := G.good n
  have hpm := ((hc p).mpr (Or.inr (Or.inr hp))).2
  have hqm : q ≤ m := Nat.le_trans hqp hpm
  have hqw : S q (a (n+2)) := by
    rcases (hc q).mp ⟨hq,hqm⟩ with e|e|e
    · exact False.elim (Nat.lt_irrefl q (hearly n (by omega) q e))
    · exact False.elim (Nat.lt_irrefl q (hearly (n+1) (by omega) q e))
    · exact e
  have hno : ¬ ∃ r, q < r ∧ S r (a (n+2)) := by
    intro h
    obtain ⟨t, ht, hlt, htrim⟩ := A.trim hw h
    have htu : Disjoint S t (a n) := fun r hr => hu r ((htrim r).mp hr).1
    have htv : Disjoint S t (a (n+1)) := fun r hr => hv r ((htrim r).mp hr).1
    have htc : Cut P S q (a n) (a (n+1)) t := by
      intro r
      constructor
      · intro ⟨hpr,hrq⟩
        rcases (hc r).mp ⟨hpr, Nat.le_trans hrq hqm⟩ with e|e|e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr ((htrim r).mpr ⟨e,hrq⟩))
      · rintro (e|e|e)
        · exact ⟨A.support_prime e, Nat.le_of_lt (hearly n (by omega) r e)⟩
        · exact ⟨A.support_prime e, Nat.le_of_lt (hearly (n+1) (by omega) r e)⟩
        · exact ⟨A.support_prime ((htrim r).mp e).1, ((htrim r).mp e).2⟩
    have hqt := (htrim q).mpr ⟨hqw, Nat.le_refl q⟩
    have hfresh (i : Nat) (hi : i < n+2) (e : a i = t) : False := by
      have hqi : S q (a i) := e ▸ hqt
      exact Nat.lt_irrefl q (hearly i hi q hqi)
    exact Nat.not_lt_of_ge (G.smallest n t ⟨ht, htu, htv, q, htc⟩ hfresh) hlt
  intro r
  constructor
  · intro ⟨hpr,hrq⟩
    exact (hc r).mp ⟨hpr, Nat.le_trans hrq hqm⟩
  · rintro (e|e|e)
    · exact ⟨A.support_prime e, Nat.le_of_lt (hearly n (by omega) r e)⟩
    · exact ⟨A.support_prime e, Nat.le_of_lt (hearly (n+1) (by omega) r e)⟩
    · exact ⟨A.support_prime e, Nat.le_of_not_gt (fun hgt => hno ⟨r,hgt,e⟩)⟩

theorem all_large_cuts {P S a} (A : Arithmetic P S) (G : Greedy P S a)
    {q : Nat} (hq : P q) (hq3 : 3 ≤ q) :
    ∃ n, Cut P S q (a n) (a (n+1)) (a (n+2)) := by
  by_cases h : q = 3
  · subst q; exact ⟨0,G.seed_cut⟩
  · obtain ⟨n, _, _, hc⟩ := first_cut A G hq (by omega)
    exact ⟨n,hc⟩

theorem no_small_cuts {P S a} (A : Arithmetic P S) (G : Greedy P S a)
    (n q : Nat) (hc : Cut P S q (a n) (a (n+1)) (a (n+2))) : 3 ≤ q := by
  by_cases hsmall : 3 ≤ q
  · exact hsmall
  exfalso
  have honeq (i : Nat) (hi : i = n ∨ i = n+1 ∨ i = n+2) :
      a i = 1 ∨ S 2 (a i) := by
    by_cases h : a i = 1
    · exact Or.inl h
    · right
      have hp0 := G.pos i
      obtain ⟨p,hp⟩ := A.support_nonempty (show 1 < a i by omega)
      obtain rfl|rfl|rfl := hi
      all_goals
        have hl : p ≤ q := ((hc p).mpr (by first | exact Or.inl hp | exact Or.inr (Or.inl hp) | exact Or.inr (Or.inr hp))).2
        have h2 := A.prime_min (A.support_prime hp)
        have hh : p = 2 := by omega
        simpa [hh] using hp
  have hd := (G.good n).2
  rcases honeq n (Or.inl rfl) with h0|h0 <;>
    rcases honeq (n+1) (Or.inr (Or.inl rfl)) with h1|h1 <;>
    rcases honeq (n+2) (Or.inr (Or.inr rfl)) with h2|h2
  all_goals first
  | exact (G.neighbors n 2 h0 h1)
  | exact hd.1 2 h2 h0
  | exact hd.2.1 2 h2 h1
  | have hh := G.inj (h0.trans h1.symm); omega
  | have hh := G.inj (h0.trans h2.symm); omega
  | have hh := G.inj (h1.trans h2.symm); omega

#print axioms prime_support_unbounded
#print axioms first_cut
#print axioms all_large_cuts
#print axioms no_small_cuts
open Finset

def Support (p x : Nat) : Prop := p.Prime ∧ p ∣ x

def radix (x : Nat) : Nat := ∏ p ∈ x.primeFactors, p

def pn (q : Nat) : Finset Nat := (Finset.range (q+1)).filter Nat.Prime

private theorem in_pn (p q : Nat) : p ∈ pn q ↔ p.Prime ∧ p ≤ q := by
  simp [pn, and_comm]

private theorem in_support {p x : Nat} (hx : x ≠ 0) : p ∈ x.primeFactors ↔ Support p x := by
  simp [Nat.mem_primeFactors, Support, hx]

private theorem prime_dvd_multi {p : Nat} (hp : p.Prime) (s : Multiset Nat)
    (hs : ∀ x ∈ s, x.Prime) : p ∣ s.prod ↔ p ∈ s := by
  induction s using Multiset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | cons x s ih =>
    have hx : x.Prime := hs x (by simp)
    have hh : p ∣ x ↔ p = x := by
      rw [Nat.dvd_prime hx]
      simp [hp.ne_one]
    rw [Multiset.prod_cons, hp.dvd_mul, hh, ih (fun y hy => hs y (by simp [hy])), Multiset.mem_cons]

private theorem pos_multi (s : Multiset Nat) (hs : ∀ x ∈ s, x.Prime) : 0 < s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.prod_cons]
    exact Nat.mul_pos (hs x (by simp)).pos (ih (fun y hy => hs y (by simp [hy])))

theorem arithmetic : Arithmetic Nat.Prime Support := by
  refine ⟨fun hp => hp.1, Nat.Prime.two_le, ?_, ?_, ?_⟩
  · intro x hx
    exact Nat.exists_prime_and_dvd (by omega)
  · intro q hq
    refine ⟨∏ p ∈ pn q, p, ?_⟩
    intro u v hu hv
    let good := (pn q).filter (fun p => ¬ p ∣ u ∧ ¬ p ∣ v)
    let w := ∏ p ∈ good, p
    have hpr (p : Nat) (hp : p ∈ good) : p.Prime :=
      ((in_pn p q).mp (Finset.mem_filter.mp hp).1).1
    have hw : 0 < w := Finset.prod_pos fun p hp => (hpr p hp).pos
    have wd : w ∣ ∏ p ∈ pn q, p :=
      Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)
    have hB : 0 < ∏ p ∈ pn q, p := Finset.prod_pos fun p hp => ((in_pn p q).mp hp).1.pos
    have hmem (p : Nat) : Support p w ↔ p ∈ good := by
      rw [← in_support hw.ne', Nat.primeFactors_prod hpr]
    have hqg : q ∈ good := by
      exact Finset.mem_filter.mpr ⟨(in_pn q q).mpr ⟨hq, le_rfl⟩,
        fun h => (Nat.lt_irrefl _) (hu q ⟨hq,h⟩), fun h => (Nat.lt_irrefl _) (hv q ⟨hq,h⟩)⟩
    refine ⟨w, hw, Nat.le_of_dvd hB wd, ?_, ?_, ?_, (hmem q).mpr hqg⟩
    · exact fun p hp hu' => (Finset.mem_filter.mp ((hmem p).mp hp)).2.1 hu'.2
    · exact fun p hp hv' => (Finset.mem_filter.mp ((hmem p).mp hp)).2.2 hv'.2
    · intro p
      constructor
      · intro ⟨hpp,hpq⟩
        by_cases hpu : p ∣ u
        · exact Or.inl ⟨hpp,hpu⟩
        by_cases hpv : p ∣ v
        · exact Or.inr (Or.inl ⟨hpp,hpv⟩)
        exact Or.inr (Or.inr ((hmem p).mpr (Finset.mem_filter.mpr ⟨(in_pn p q).mpr ⟨hpp,hpq⟩,hpu,hpv⟩)))
      · rintro (h|h|h)
        · exact ⟨h.1, (hu p h).le⟩
        · exact ⟨h.1, (hv p h).le⟩
        · exact (in_pn p q).mp (Finset.mem_filter.mp ((hmem p).mp h)).1
  · intro q w hw hh
    obtain ⟨p,hpq,hp⟩ := hh
    let f : Multiset Nat := w.primeFactorsList
    have hfp (i : Nat) (hi : i ∈ f) : i.Prime := Nat.prime_of_mem_primeFactorsList hi
    have hfw : f.prod = w := Nat.prod_primeFactorsList hw.ne'
    let g := f.filter (· ≤ q)
    let b := f.filter (fun i => ¬ i ≤ q)
    have hg (i : Nat) (hi : i ∈ g) : i.Prime := hfp i (Multiset.mem_filter.mp hi).1
    have hb (i : Nat) (hi : i ∈ b) : i.Prime := hfp i (Multiset.mem_filter.mp hi).1
    have hpg := pos_multi g hg
    have hpb := pos_multi b hb
    have hpb' : p ∈ b := Multiset.mem_filter.mpr ⟨(Nat.mem_primeFactorsList hw.ne').mpr hp, by omega⟩
    have hpbd : p ∣ b.prod := (prime_dvd_multi hp.1 b hb).mpr hpb'
    have hpble := Nat.le_of_dvd hpb hpbd
    have hlarge : 1 < b.prod := by have := hp.1.two_le; omega
    have hmul : g.prod*b.prod = w :=
      (Multiset.prod_filter_mul_prod_filter_not (s:=f) (· ≤ q)).trans hfw
    refine ⟨g.prod, hpg, ?_, ?_⟩
    · rw [← hmul]
      simpa using Nat.mul_lt_mul_of_pos_left hlarge hpg
    · intro p
      constructor
      · intro hp
        have hpg' := (prime_dvd_multi hp.1 g hg).mp hp.2
        exact ⟨(Nat.mem_primeFactorsList hw.ne').mp (Multiset.mem_filter.mp hpg').1,
          (Multiset.mem_filter.mp hpg').2⟩
      · rintro ⟨hp,hpq⟩
        exact ⟨hp.1,(prime_dvd_multi hp.1 g hg).mpr
          (Multiset.mem_filter.mpr ⟨(Nat.mem_primeFactorsList hw.ne').mpr hp,hpq⟩)⟩

theorem coprime_iff_disjoint (u v : Nat) : u.Coprime v ↔ Disjoint Support u v := by
  classical
  rw [← not_iff_not, Nat.Prime.not_coprime_iff_dvd]
  constructor
  · rintro ⟨p,hp,hu,hv⟩ h
    exact h p ⟨hp,hu⟩ ⟨hp,hv⟩
  · intro h
    by_contra h'
    apply h
    rintro p ⟨hp,hu⟩ ⟨_,hv⟩
    exact h' ⟨p,hp,hu,hv⟩

theorem cut_iff_radix {q u v w : Nat} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    Cut Nat.Prime Support q u v w ↔ radix (u*v*w) = ∏ p ∈ pn q, p := by
  have hy : 0 < u*v*w := Nat.mul_pos (Nat.mul_pos hu hv) hw
  have hpf (p : Nat) : p ∈ (u*v*w).primeFactors ↔ Support p u ∨ Support p v ∨ Support p w := by
    rw [in_support hy.ne']
    constructor
    · rintro ⟨hp,hd⟩
      rcases hp.dvd_mul.mp hd with hd|hd
      · rcases hp.dvd_mul.mp hd with hd|hd
        · exact Or.inl ⟨hp,hd⟩
        · exact Or.inr (Or.inl ⟨hp,hd⟩)
      · exact Or.inr (Or.inr ⟨hp,hd⟩)
    · rintro (⟨hp,hd⟩|⟨hp,hd⟩|⟨hp,hd⟩)
      · exact ⟨hp,hp.dvd_mul.mpr (Or.inl (hp.dvd_mul.mpr (Or.inl hd)))⟩
      · exact ⟨hp,hp.dvd_mul.mpr (Or.inl (hp.dvd_mul.mpr (Or.inr hd)))⟩
      · exact ⟨hp,hp.dvd_mul.mpr (Or.inr hd)⟩
  constructor
  · intro hc
    have he : (u*v*w).primeFactors = pn q := by
      ext p
      rw [in_pn, hpf, hc p]
    exact congrArg (fun t : Finset Nat => ∏ p ∈ t, p) he
  · intro hr
    have h1 : (radix (u*v*w)).primeFactors = (u*v*w).primeFactors :=
      Nat.primeFactors_prod (fun p hp => (Nat.mem_primeFactors.mp hp).1)
    have h2 : (∏ p ∈ pn q, p).primeFactors = pn q :=
      Nat.primeFactors_prod (fun p hp => ((in_pn p q).mp hp).1)
    have he : (u*v*w).primeFactors = pn q := h1.symm.trans ((congrArg Nat.primeFactors hr).trans h2)
    intro p
    rw [← in_pn, ← hpf, he]

theorem exact_radix_range {a : Nat → Nat} (g : Greedy Nat.Prime Support a) (r : Nat) :
    (∃ n, radix (a n * a (n+1) * a (n+2)) = r) ↔
    ∃ q, q.Prime ∧ 3 ≤ q ∧ r = ∏ p ∈ pn q, p := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨hw, hu, hv, q, hq⟩ := g.good n
    have h3 := no_small_cuts arithmetic g n q hq
    have hrad := (cut_iff_radix (g.pos n) (g.pos (n+1)) hw).mp hq
    have hseed : ∃ p, p.Prime ∧ p ≤ q := ⟨3, by decide, h3⟩
    obtain ⟨p,hp,hpmax⟩ : ∃ p, (p.Prime ∧ p ≤ q) ∧
        ∀ i, p.Prime → p ≤ q → i.Prime → i ≤ q → i ≤ p := by
      let s := pn q
      have hs : s.Nonempty := ⟨3,(in_pn ..).mpr (by exact ⟨by decide,h3⟩)⟩
      let p := s.max' hs
      refine ⟨p, (in_pn ..).mp (s.max'_mem hs), ?_⟩
      intro i _ _ hip hiq
      exact s.le_max' i ((in_pn ..).mpr ⟨hip,hiq⟩)
    have hpp : 3 ≤ p := hpmax 3 hp.1 hp.2 (by decide) h3
    have he : pn q = pn p := by
      ext z
      simp only [in_pn]
      exact ⟨fun h => ⟨h.1,hpmax _ hp.1 hp.2 h.1 h.2⟩,
        fun h => ⟨h.1, h.2.trans hp.2⟩⟩
    rw [he] at hrad
    exact ⟨p,hp.1,hpp,hn.symm.trans hrad⟩
  · rintro ⟨q,hq,hq3,rfl⟩
    obtain ⟨n,hn⟩ := all_large_cuts arithmetic g hq hq3
    exact ⟨n,(cut_iff_radix (g.pos n) (g.pos (n+1)) (g.pos (n+2))).mp hn⟩

#print axioms arithmetic
#print axioms cut_iff_radix
#print axioms exact_radix_range

noncomputable def candidate (l : List Nat) : Set Nat :=
  {w | w ∉ l ∧ Good Nat.Prime Support (l.getD 1 0) (l.getD 0 0) w}

noncomputable def next (l : List Nat) : Nat := sInf (candidate l)

noncomputable def terms : Nat → List Nat
  | 0 => [2,1]
  | n+1 => next (terms n) :: terms n

noncomputable def a : Nat → Nat
  | 0 => 1
  | 1 => 2
  | n+2 => next (terms n)

private theorem mem_sum {x : Nat} {l : List Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons hd tl ih =>
    simp only [List.mem_cons, List.sum_cons] at *
    rcases h with rfl|hh
    · omega
    · have := ih hh; omega

private theorem candidate_nonempty (u v : Nat) (rest : List Nat)
    (hpos : ∀ x ∈ u::v::rest, 0 < x) : (candidate (u::v::rest)).Nonempty := by
  let b := (u::v::rest).sum
  obtain ⟨q,hqB,hq⟩ := Nat.exists_infinite_primes (b+1)
  have hl (x : Nat) (hx : x ∈ u::v::rest) (p : Nat) (hp : Support p x) : p < q := by
    have hpx := Nat.le_of_dvd (hpos x hx) hp.2
    have hxb : x ≤ b := mem_sum hx
    omega
  obtain ⟨B,hB⟩ := arithmetic.fill_uniform hq
  obtain ⟨w,hw,hwB,h1,h2,hc,hqw⟩ :=
    hB v u (hl v (by simp)) (hl u (by simp))
  refine ⟨w, ?_⟩
  change w ∉ u::v::rest ∧ Good Nat.Prime Support v u w
  exact ⟨fun h => Nat.lt_irrefl q (hl w h q hqw), ⟨hw,h1,h2,q,hc⟩⟩

private theorem terms_state (n : Nat) :
    (∃ u v l, terms n = u::v::l) ∧ ∀ x ∈ terms n, 0 < x := by
  induction n with
  | zero =>
    refine ⟨⟨2,1,[],rfl⟩,?_⟩
    intro x hx
    simp [terms] at hx
    omega
  | succ n ih =>
    obtain ⟨⟨u,v,l,he⟩,hp⟩ := ih
    have hnon : (candidate (terms n)).Nonempty := by
      rw [he] at hp ⊢
      exact candidate_nonempty u v l hp
    have hh := Nat.sInf_mem hnon
    change next (terms n) ∉ terms n ∧ Good _ _ _ _ (next (terms n)) at hh
    refine ⟨⟨next (terms n),u,v::l,by rw [terms,he]⟩,?_⟩
    intro x hx
    rw [terms] at hx
    rcases List.mem_cons.mp hx with e|e
    · subst x; exact hh.2.1
    · exact hp x e

private theorem next_member (n : Nat) : next (terms n) ∈ candidate (terms n) := by
  obtain ⟨⟨u,v,l,e⟩,h⟩ := terms_state n
  have hn : (candidate (terms n)).Nonempty := by
    rw [e] at h ⊢
    exact candidate_nonempty u v l h
  exact Nat.sInf_mem hn

private theorem a_head (n : Nat) : (terms n).getD 0 0 = a (n+1) := by
  cases n <;> rfl

private theorem a_tail (n : Nat) : (terms n).getD 1 0 = a n := by
  cases n with
  | zero => rfl
  | succ n => exact a_head n

private theorem good_step (n : Nat) : Good Nat.Prime Support (a n) (a (n+1)) (a (n+2)) := by
  have hh := next_member n
  change next (terms n) ∉ terms n ∧ Good _ _ _ _ (next (terms n)) at hh
  rw [a_tail, a_head] at hh
  exact hh.2

private theorem min_step (n w : Nat) (h : Good Nat.Prime Support (a n) (a (n+1)) w)
    (h' : w ∉ terms n) : a (n+2) ≤ w := by
  have hh : w ∈ candidate (terms n) := by
    change w ∉ terms n ∧ Good _ _ _ _ w
    rw [a_tail, a_head]
    exact ⟨h', h⟩
  exact Nat.sInf_le hh

private theorem term_indices (n x : Nat) : x ∈ terms n ↔ ∃ i, i < n+2 ∧ a i = x := by
  induction n with
  | zero =>
    constructor
    · intro hx
      simp [terms] at hx
      rcases hx with rfl|rfl
      · exact ⟨1,by decide,rfl⟩
      · exact ⟨0,by decide,rfl⟩
    · rintro ⟨i,hi,hx⟩
      have hor : i = 0 ∨ i = 1 := by omega
      rcases hor with rfl|rfl
      · simp [a] at hx; simp [terms,← hx]
      · simp [a] at hx; simp [terms,← hx]
  | succ n ih =>
    rw [terms, List.mem_cons, ih]
    constructor
    · rintro (rfl|⟨i,hi,e⟩)
      · exact ⟨n+2,by omega,rfl⟩
      · exact ⟨i,by omega,e⟩
    · rintro ⟨i,hi,e⟩
      by_cases ee : i = n+2
      · subst i; exact Or.inl e.symm
      · exact Or.inr ⟨i,by omega,e⟩

private theorem seed_cut_123 : Cut Nat.Prime Support 3 1 2 3 := by
  intro p
  constructor
  · intro ⟨hp,hp3⟩
    have ht := hp.two_le
    have hor : p = 2 ∨ p = 3 := by omega
    rcases hor with rfl|rfl
    · exact Or.inr (Or.inl ⟨by decide,dvd_refl _⟩)
    · exact Or.inr (Or.inr ⟨by decide,dvd_refl _⟩)
  · rintro (h|h|h)
    · exact False.elim (h.1.not_dvd_one h.2)
    · exact ⟨h.1,(Nat.le_of_dvd (by decide) h.2).trans (by decide)⟩
    · exact ⟨h.1,Nat.le_of_dvd (by decide) h.2⟩

private theorem a_two : a 2 = 3 := by
  have hg : Good Nat.Prime Support (a 0) (a 1) 3 := by
    refine ⟨by decide, (coprime_iff_disjoint ..).mp (by decide), (coprime_iff_disjoint ..).mp (by decide),
      3, seed_cut_123⟩
  have hle : a 2 ≤ 3 := min_step 0 3 hg (by simp [terms])
  have hp : 0 < a 2 := (good_step 0).1
  have hn := next_member 0
  change a 2 ∉ [2,1] ∧ _ at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  omega

theorem greedy_exact : Greedy Nat.Prime Support a := by
  constructor
  · intro n
    cases n with
    | zero => decide
    | succ n =>
      cases n with
      | zero => decide
      | succ n => exact (good_step n).1
  · intro i j h
    have hl (i j : Nat) (hi : i < j) : a i ≠ a j := by
      intro e
      by_cases hj : 2 ≤ j
      · obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hj
        have he : j = n+2 := by omega
        rw [he] at hi e
        exact (next_member n).1 ((term_indices n _).mpr ⟨i,hi,e⟩)
      · have he : i = 0 ∧ j = 1 := by omega
        rcases he with ⟨rfl,rfl⟩
        change 1 = 2 at e
        omega
    by_cases h' : i = j
    · exact h'
    · exfalso
      by_cases hij : i < j
      · exact hl i j hij h
      · exact hl j i (by omega) h.symm
  · intro n
    cases n with
    | zero => exact (coprime_iff_disjoint ..).mp (by decide)
    | succ n => exact fun p hp hq => (good_step n).2.2.1 p hq hp
  · intro i p hi hp
    have hr : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hr with (rfl|rfl|rfl)
    · exact False.elim (hp.1.not_dvd_one hp.2)
    · exact Nat.le_trans (Nat.le_of_dvd (by decide) hp.2) (by decide)
    · have h : a 2 = 3 := a_two
      exact Nat.le_of_dvd (by decide) ((by rw [←h]; exact hp.2) : p ∣ 3)
  · rw [a_two]
    exact seed_cut_123
  · exact good_step
  · intro n w hw h
    exact min_step n w hw (fun hm => by
      obtain ⟨i,hi,e⟩ := (term_indices n w).mp hm
      exact h i hi e)

theorem a374916_exact (r : Nat) :
    (∃ n, radix (a n * a (n+1) * a (n+2)) = r) ↔
    ∃ q, q.Prime ∧ 3 ≤ q ∧ r = ∏ p ∈ pn q, p :=
  exact_radix_range greedy_exact r

#print axioms greedy_exact
#print axioms a374916_exact

private theorem terms_reverse (n : Nat) : (terms n).reverse = (List.range (n+2)).map a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [terms, List.reverse_cons, ih]
    change ((List.range (n+2)).map a) ++ [next (terms n)] = (List.range ((n+2)+1)).map a
    conv_rhs => rw [List.range_succ, List.map_append]
    rfl

/-- The standard one-based indexing, with the same newest-first list encoding as the OEIS formal statement. -/
noncomputable def oeisA (n : Nat) : Nat := (terms n).reverse.getD (n-1) 0

theorem oeisA_eq_shift (n : Nat) : oeisA n = a (n-1) := by
  unfold oeisA
  rw [terms_reverse, List.getD_eq_getElem?_getD]
  have hlen : n-1 < ((List.range (n+2)).map a).length := by simp; omega
  rw [List.getElem?_eq_getElem hlen, Option.getD_some, List.getElem_map, List.getElem_range]

/-- Literal predicate defining the next term, with no abstract support conditions. -/
theorem next_literal (n : Nat) :
    next (terms n) = sInf {w : Nat |
      0 < w ∧ w ∉ terms n ∧ w.Coprime ((terms n).getD 0 0) ∧
      w.Coprime ((terms n).getD 1 0) ∧
      ∃ q, radix ((terms n).getD 1 0 * (terms n).getD 0 0 * w) = ∏ p ∈ pn q, p} := by
  unfold next
  congr 1
  ext w
  have h₁ : 0 < (terms n).getD 1 0 := a_tail n ▸ greedy_exact.pos n
  have h₀ : 0 < (terms n).getD 0 0 := a_head n ▸ greedy_exact.pos (n+1)
  constructor
  · intro h
    change w ∉ terms n ∧ Good _ _ _ _ w at h
    obtain ⟨hnew,hw,h1,h0,q,hq⟩ := h
    exact ⟨hw,hnew,(coprime_iff_disjoint ..).mpr h0,(coprime_iff_disjoint ..).mpr h1,q,
      (cut_iff_radix h₁ h₀ hw).mp hq⟩
  · rintro ⟨hw,hnew,h0,h1,q,hq⟩
    exact ⟨hnew,hw,(coprime_iff_disjoint ..).mp h1,(coprime_iff_disjoint ..).mp h0,q,
      (cut_iff_radix h₁ h₀ hw).mpr hq⟩

/-- Exact one-based formulation of the manuscript's radical range. -/
theorem oeis_radix_range (r : Nat) :
    (∃ n, 1 ≤ n ∧ radix (oeisA n * oeisA (n+1) * oeisA (n+2)) = r) ↔
    ∃ q, q.Prime ∧ 3 ≤ q ∧ r = ∏ p ∈ pn q, p := by
  rw [← a374916_exact]
  constructor
  · rintro ⟨n,hn,he⟩
    use n-1
    simp only [oeisA_eq_shift] at he
    have h1 : n+1-1 = n-1+1 := by omega
    have h2 : n+2-1 = n-1+2 := by omega
    rw [h1,h2] at he
    exact he
  · rintro ⟨n,hn⟩
    refine ⟨n+1,by omega,?_⟩
    simp only [oeisA_eq_shift]
    simpa using hn

/-- The first term carrying a prime strictly larger than a threshold at least 3
completes the primorial whose largest prime is the least prime above the threshold. -/
theorem first_prime_above (k : Nat) (hk : 3 ≤ k) :
    ∃ q n, q.Prime ∧ k < q ∧
      (∀ p, p.Prime → k < p → q ≤ p) ∧
      (∃ p, p.Prime ∧ k < p ∧ p ∣ a (n+2)) ∧
      (∀ i, i < n+2 → ∀ p, p.Prime → p ∣ a i → p ≤ k) ∧
      radix (a n * a (n+1) * a (n+2)) = ∏ p ∈ pn q, p := by
  have hex : ∃ p, p.Prime ∧ k < p := by
    obtain ⟨p,h1,h2⟩ := Nat.exists_infinite_primes (k+1)
    exact ⟨p,h2,by omega⟩
  let q := Nat.find hex
  have hq : q.Prime ∧ k < q := Nat.find_spec hex
  have hmin (p : Nat) (hp : p.Prime) (hpk : k < p) : q ≤ p := Nat.find_min' hex ⟨hp,hpk⟩
  obtain ⟨n, ⟨p,hqp,hp⟩, he, hcut⟩ := first_cut arithmetic greedy_exact hq.1 (by have := hq.2; omega)
  refine ⟨q,n,hq.1,hq.2,hmin,⟨p,hp.1,hq.2.trans_le hqp,hp.2⟩,?_,?_⟩
  · intro i hi p hpp hpa
    have hpq := he i hi p ⟨hpp,hpa⟩
    by_contra! hpk
    exact (Nat.not_lt_of_ge (hmin p hpp hpk)) hpq
  · exact (cut_iff_radix (greedy_exact.pos n) (greedy_exact.pos (n+1)) (greedy_exact.pos (n+2))).mp hcut

#print axioms oeisA_eq_shift
#print axioms next_literal
#print axioms oeis_radix_range
#print axioms first_prime_above

end A374916

