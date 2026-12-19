module
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Exact finite and algebraic groundwork for the A119251 manuscript.
The analytic asymptotic is not asserted in this file. -/
set_option maxHeartbeats 1000000
namespace A119251

/-- Positive natural numbers with no prime occurring to exponent exactly one. -/
def Powerful (t : ℕ) : Prop :=
  t ≠ 0 ∧ ∀ q : ℕ, t.factorization q ≠ 1

/-- The actual source property: exactly one prime has exponent one. -/
def OneSimple (n : ℕ) : Prop :=
  n ≠ 0 ∧ ∃! p : ℕ, p.Prime ∧ n.factorization p = 1

/-- Ordered factorization with the simple prime first. -/
def Split (n : ℕ) (pt : ℕ × ℕ) : Prop :=
  pt.1.Prime ∧ Powerful pt.2 ∧ ¬ pt.1 ∣ pt.2 ∧ n = pt.1 * pt.2

theorem powerful_iff_exponents (t : ℕ) :
    Powerful t ↔ t ≠ 0 ∧ ∀ q : ℕ, 0 < t.factorization q → 2 ≤ t.factorization q := by
  constructor
  · rintro ⟨ht,h⟩
    exact ⟨ht, fun q hq => by have := h q; omega⟩
  · rintro ⟨ht,h⟩
    refine ⟨ht, fun q hq => ?_⟩
    have := h q (by omega)
    omega

theorem powerful_one : Powerful 1 := by
  simp [Powerful]

private theorem dvd_of_fac_pos {n p : ℕ} (h : 0 < n.factorization p) : p ∣ n := by
  by_contra hn
  rw [Nat.factorization_eq_zero_of_not_dvd hn] at h
  omega

private theorem prime_of_fac_pos {n p : ℕ} (h : 0 < n.factorization p) : p.Prime := by
  by_contra hp
  rw [Nat.factorization_eq_zero_of_not_prime n hp] at h
  omega

private theorem first_from_split {n p t : ℕ} (h : Split n (p,t)) :
    p.Prime ∧ n.factorization p = 1 := by
  rcases h with ⟨hp,ht,hn,he⟩
  change n = p*t at he
  refine ⟨hp, ?_⟩
  rw [he, Nat.factorization_mul hp.ne_zero ht.1, hp.factorization, Finsupp.add_apply]
  simp [Nat.factorization_eq_zero_of_not_dvd hn]

private theorem other_from_split {n p t : ℕ} (h : Split n (p,t)) {q : ℕ}
    (hq : n.factorization q = 1) : q = p := by
  by_contra hne
  rcases h with ⟨hp,ht,_,he⟩
  change n=p*t at he
  have hfactor := Nat.factorization_mul hp.ne_zero ht.1
  have hfactor' := DFunLike.congr_fun hfactor q
  have hs : (p.factorization : ℕ →₀ ℕ) q = 0 := by
    simpa [Finsupp.single_apply, hne, Ne.symm hne] using
      DFunLike.congr_fun hp.factorization q
  rw [Finsupp.add_apply, hs, zero_add] at hfactor'
  exact ht.2 q (hfactor'.symm.trans (he ▸ hq))

private theorem split_exists_of_one {n : ℕ} (hn : OneSimple n) : ∃ pt, Split n pt := by
  rcases hn with ⟨hn, ⟨p,⟨hp,hp1⟩,hu⟩⟩
  obtain ⟨t,ht⟩ := dvd_of_fac_pos (show 0 < n.factorization p by omega)
  have ht0 : t ≠ 0 := by intro h; apply hn; rw [ht,h,mul_zero]
  have hfac (q : ℕ) :
      n.factorization q = (Finsupp.single p 1 : ℕ →₀ ℕ) q + t.factorization q := by
    rw [ht, Nat.factorization_mul hp.ne_zero ht0, hp.factorization, Finsupp.add_apply]
  have htp : t.factorization p = 0 := by
    have h := hfac p
    rw [Finsupp.single_eq_same, hp1] at h
    omega
  refine ⟨(p,t),hp,⟨ht0,?_⟩,?_,ht⟩
  · intro q hq
    by_cases he : q = p
    · subst q
      exact (by decide : (0 : ℕ) ≠ 1) (htp.symm.trans hq)
    have he1 := hfac q
    simp [he, hq] at he1
    have hqp : q.Prime := prime_of_fac_pos (by omega : 0 < n.factorization q)
    exact he (hu q ⟨hqp,he1⟩)
  · intro h
    have := hp.factorization_pos_of_dvd ht0 h
    omega

/-- The product of the singled-out prime and coprime powerful part is unique. -/
theorem oneSimple_iff_unique_split (n : ℕ) :
    OneSimple n ↔ ∃! pt : ℕ × ℕ, Split n pt := by
  constructor
  · intro h
    obtain ⟨⟨p,t⟩, hpt⟩ := split_exists_of_one h
    refine ⟨(p,t),hpt,?_⟩
    rintro ⟨q,s⟩ hqs
    have hqp : q = p := other_from_split hpt (first_from_split hqs).2
    subst q
    have hh : p*s = p*t := hqs.2.2.2.symm.trans hpt.2.2.2
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hpt.1.pos hh)
  · rintro ⟨⟨p,t⟩,hpt,_⟩
    refine ⟨?_, ⟨p, first_from_split hpt, fun q hq => other_from_split hpt hq.2⟩⟩
    rw [hpt.2.2.2]
    exact mul_ne_zero hpt.1.ne_zero hpt.2.1.1

/-- Prime powers with even exponent go into the square factor; each odd exponent
contributes one copy to the squarefree cubic factor. -/
def squareExponent (e : ℕ) : ℕ := (e - 3*(e%2))/2

def cubeExponent (e : ℕ) : ℕ := e%2

private theorem exponent_split (e : ℕ) (h : e ≠ 1) :
    e = 2*squareExponent e + 3*cubeExponent e := by
  unfold squareExponent cubeExponent
  omega

private theorem exponent_unique {e a b : ℕ} (hb : b ≤ 1) (h : e = 2*a + 3*b) :
    a = squareExponent e ∧ b = cubeExponent e := by
  unfold squareExponent cubeExponent
  omega

def PowerSplit (n : ℕ) (ab : ℕ × ℕ) : Prop :=
  ab.1 ≠ 0 ∧ Squarefree ab.2 ∧ n = ab.1^2 * ab.2^3

private theorem power_split_exists {n : ℕ} (hn : Powerful n) :
    ∃ ab, PowerSplit n ab := by
  let f := n.factorization.mapRange squareExponent (by decide)
  let g := n.factorization.mapRange cubeExponent (by decide)
  have hf (q : ℕ) (hq : q ∈ f.support) : q.Prime := by
    apply Nat.prime_of_mem_primeFactors
    exact Finsupp.support_mapRange hq
  have hg (q : ℕ) (hq : q ∈ g.support) : q.Prime := by
    apply Nat.prime_of_mem_primeFactors
    exact Finsupp.support_mapRange hq
  let a := f.prod (· ^ ·)
  let b := g.prod (· ^ ·)
  have ha0 : a ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun q hq => pow_ne_zero _ (hf _ hq).ne_zero)
  have hb0 : b ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun q hq => pow_ne_zero _ (hg _ hq).ne_zero)
  have ha : a.factorization = f := Nat.factorization_prod_pow_eq_self hf
  have hb : b.factorization = g := Nat.factorization_prod_pow_eq_self hg
  have hbs : Squarefree b := Nat.squarefree_of_factorization_le_one hb0 (fun q => by
    rw [hb]
    change cubeExponent (n.factorization q) ≤ 1
    unfold cubeExponent
    omega)
  refine ⟨(a,b),ha0,hbs,?_⟩
  apply Nat.eq_of_factorization_eq hn.1 (mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ hb0))
  intro q
  rw [Nat.factorization_mul (pow_ne_zero _ ha0) (pow_ne_zero _ hb0),
    Nat.factorization_pow, Nat.factorization_pow, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ha, hb]
  exact exponent_split (n.factorization q) (hn.2 q)

private theorem factor_eq_power_split {n a b : ℕ} (h : PowerSplit n (a,b)) (q : ℕ) :
    n.factorization q = 2*a.factorization q + 3*b.factorization q := by
  rcases h with ⟨ha,hb,he⟩
  change n=a^2*b^3 at he
  rw [he, Nat.factorization_mul (pow_ne_zero _ ha) (pow_ne_zero _ hb.ne_zero),
    Nat.factorization_pow, Nat.factorization_pow, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]

/-- Exactly the positive powerful integers have a unique a²b³ decomposition with squarefree b. -/
theorem powerful_iff_unique_square_cube (n : ℕ) :
    Powerful n ↔ ∃! ab : ℕ × ℕ, PowerSplit n ab := by
  constructor
  · intro hn
    obtain ⟨⟨a,b⟩,hab⟩ := power_split_exists hn
    refine ⟨(a,b),hab, ?_⟩
    rintro ⟨A,B⟩ hAB
    have hs (q : ℕ) := exponent_unique (hab.2.1.natFactorization_le_one q)
      (factor_eq_power_split hab q)
    have hS (q : ℕ) := exponent_unique (hAB.2.1.natFactorization_le_one q)
      (factor_eq_power_split hAB q)
    exact Prod.ext
      (Nat.eq_of_factorization_eq hAB.1 hab.1 fun q => (hS q).1.trans (hs q).1.symm)
      (Nat.eq_of_factorization_eq hAB.2.1.ne_zero hab.2.1.ne_zero fun q =>
        (hS q).2.trans (hs q).2.symm)
  · rintro ⟨⟨a,b⟩,hs,_⟩
    refine ⟨?_, fun q hq => ?_⟩
    · rw [hs.2.2]
      exact mul_ne_zero (pow_ne_zero _ hs.1) (pow_ne_zero _ hs.2.1.ne_zero)
    · have := factor_eq_power_split hs q
      omega

#print axioms oneSimple_iff_unique_split
#print axioms powerful_iff_unique_square_cube
open Finset

noncomputable def oneSimpleUpTo (B : ℕ) : Finset ℕ := by
  classical
  exact (range (B+1)).filter OneSimple

noncomputable def powerfulUpTo (B : ℕ) : Finset ℕ := by
  classical
  exact (range (B+1)).filter Powerful

noncomputable def primesAvoiding (B t : ℕ) : Finset ℕ := by
  classical
  exact (range (B+1)).filter (fun p => p.Prime ∧ ¬ p ∣ t)

private theorem mem_oneSimpleUpTo {B n : ℕ} :
    n ∈ oneSimpleUpTo B ↔ n ≤ B ∧ OneSimple n := by
  classical
  simp [oneSimpleUpTo]

private theorem mem_powerfulUpTo {B n : ℕ} :
    n ∈ powerfulUpTo B ↔ n ≤ B ∧ Powerful n := by
  classical
  simp [powerfulUpTo]

private theorem mem_primesAvoiding {B t p : ℕ} :
    p ∈ primesAvoiding B t ↔ p ≤ B ∧ p.Prime ∧ ¬ p ∣ t := by
  classical
  simp [primesAvoiding]

/-- Exact finite counting identity in the manuscript. Division is integer
division, so this is at the exact integral cutoff. -/
theorem finite_count (B : ℕ) :
    (oneSimpleUpTo B).card =
      ∑ t ∈ powerfulUpTo B, (primesAvoiding (B/t) t).card := by
  classical
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun z _ => z.2*z.1) ?_ ?_ ?_
  · rintro ⟨t,p⟩ hz
    obtain ⟨ht,hp⟩ := Finset.mem_sigma.mp hz
    obtain ⟨htB,ht⟩ := mem_powerfulUpTo.mp ht
    obtain ⟨hpB,hp,hpd⟩ := mem_primesAvoiding.mp hp
    have hB := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero ht.1)).mp hpB
    have h : Split (p*t) (p,t) := ⟨hp,ht,hpd,rfl⟩
    have he : ∃! pt, Split (p*t) pt := by
      refine ⟨(p,t),h,?_⟩
      rintro ⟨q,s⟩ hqs
      have hqp : q = p := other_from_split h (first_from_split hqs).2
      subst q
      have hh : p*s = p*t := hqs.2.2.2.symm
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hp.pos hh)
    exact mem_oneSimpleUpTo.mpr ⟨hB,(oneSimple_iff_unique_split _).mpr he⟩
  · rintro ⟨t,p⟩ hz ⟨s,q⟩ hw he
    obtain ⟨ht,hp⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hs,hq⟩ := Finset.mem_sigma.mp hw
    obtain ⟨_,htp⟩ := mem_powerfulUpTo.mp ht
    obtain ⟨_,hsp⟩ := mem_powerfulUpTo.mp hs
    obtain ⟨_,hpp,hpd⟩ := mem_primesAvoiding.mp hp
    obtain ⟨_,hqp,hqd⟩ := mem_primesAvoiding.mp hq
    have h1 : Split (p*t) (p,t) := ⟨hpp,htp,hpd,rfl⟩
    have h2 : Split (p*t) (q,s) := ⟨hqp,hsp,hqd,he⟩
    have hpq : q = p := other_from_split h1 (first_from_split h2).2
    subst q
    have hts : t = s := Nat.eq_of_mul_eq_mul_left hpp.pos he
    subst s
    rfl
  · intro n hn
    obtain ⟨hB,h⟩ := mem_oneSimpleUpTo.mp hn
    obtain ⟨⟨p,t⟩,hp,ht,hd,rfl⟩ := split_exists_of_one h
    have htB : t ≤ B := (Nat.le_mul_of_pos_left t hp.pos).trans hB
    have hpB : p ≤ B/t := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero ht.1)).mpr hB
    exact ⟨⟨t,p⟩,Finset.mem_sigma.mpr ⟨mem_powerfulUpTo.mpr ⟨htB,ht⟩,
      mem_primesAvoiding.mpr ⟨hpB,hp,hd⟩⟩,rfl⟩

#print axioms finite_count

noncomputable def squarefreeUpTo (B : ℕ) : Finset ℕ := by
  classical
  exact (range (B+1)).filter Squarefree

def positiveUpTo (B : ℕ) : Finset ℕ := (range (B+1)).erase 0

private theorem mem_squarefreeUpTo {B b : ℕ} :
    b ∈ squarefreeUpTo B ↔ b ≤ B ∧ Squarefree b := by
  classical
  simp [squarefreeUpTo]

private theorem mem_positiveUpTo {B a : ℕ} :
    a ∈ positiveUpTo B ↔ a ≠ 0 ∧ a ≤ B := by
  simp [positiveUpTo]

private theorem card_positiveUpTo (B : ℕ) : (positiveUpTo B).card = B := by
  rw [positiveUpTo, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
  omega

/-- The exact square-root sum from which the elementary O(sqrt B) bound follows. -/
theorem powerful_count_squarefree (B : ℕ) :
    (powerfulUpTo B).card = ∑ b ∈ squarefreeUpTo B, Nat.sqrt (B/b^3) := by
  classical
  have rhs : ((squarefreeUpTo B).sigma (fun b => positiveUpTo (Nat.sqrt (B / b^3)))).card =
      ∑ b ∈ squarefreeUpTo B, Nat.sqrt (B / b^3) := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl (fun b _ => card_positiveUpTo _)
  rw [← rhs]
  symm
  refine Finset.card_bij (fun z _ => z.2^2*z.1^3) ?_ ?_ ?_
  · rintro ⟨b,a⟩ hz
    obtain ⟨hb,ha⟩ := Finset.mem_sigma.mp hz
    obtain ⟨_,hb⟩ := mem_squarefreeUpTo.mp hb
    obtain ⟨ha0,ha⟩ := mem_positiveUpTo.mp ha
    have hB := (Nat.le_div_iff_mul_le (pow_pos (Nat.pos_of_ne_zero hb.ne_zero) _)).mp
      (Nat.le_sqrt'.mp ha)
    have h : PowerSplit (a^2*b^3) (a,b) := ⟨ha0,hb,rfl⟩
    refine mem_powerfulUpTo.mpr ⟨hB, mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ hb.ne_zero),?_⟩
    intro q hq
    change (a^2*b^3).factorization q = 1 at hq
    have := factor_eq_power_split h q
    omega
  · rintro ⟨b,a⟩ hz ⟨d,c⟩ hw he
    obtain ⟨hb,ha⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hd,hc⟩ := Finset.mem_sigma.mp hw
    obtain ⟨_,hb⟩ := mem_squarefreeUpTo.mp hb
    obtain ⟨_,hd⟩ := mem_squarefreeUpTo.mp hd
    obtain ⟨ha0,_⟩ := mem_positiveUpTo.mp ha
    obtain ⟨hc0,_⟩ := mem_positiveUpTo.mp hc
    have h1 : PowerSplit (a^2*b^3) (a,b) := ⟨ha0,hb,rfl⟩
    have h2 : PowerSplit (a^2*b^3) (c,d) := ⟨hc0,hd,he⟩
    have hs (q : ℕ) := exponent_unique (hb.natFactorization_le_one q) (factor_eq_power_split h1 q)
    have hS (q : ℕ) := exponent_unique (hd.natFactorization_le_one q) (factor_eq_power_split h2 q)
    have hac := Nat.eq_of_factorization_eq ha0 hc0 fun q => (hs q).1.trans (hS q).1.symm
    have hbd := Nat.eq_of_factorization_eq hb.ne_zero hd.ne_zero fun q => (hs q).2.trans (hS q).2.symm
    exact Sigma.ext hbd (heq_of_eq hac)
  · intro n hn
    obtain ⟨hB,h⟩ := mem_powerfulUpTo.mp hn
    obtain ⟨⟨a,b⟩,ha,hb,rfl⟩ := power_split_exists h
    have hbB : b ≤ B := (Nat.le_pow (by decide : 0 < 3)).trans
      ((Nat.le_mul_of_pos_left _ (pow_pos (Nat.pos_of_ne_zero ha) _)).trans hB)
    have haB : a ≤ Nat.sqrt (B/b^3) :=
      Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le (pow_pos (Nat.pos_of_ne_zero hb.ne_zero) _)).mpr hB)
    exact ⟨⟨b,a⟩,Finset.mem_sigma.mpr ⟨mem_squarefreeUpTo.mpr ⟨hbB,hb⟩,
      mem_positiveUpTo.mpr ⟨ha,haB⟩⟩,rfl⟩

#print axioms powerful_count_squarefree

open scoped BigOperators

abbrev PosNat := {n : ℕ // n ≠ 0}
abbrev SqFreeNat := {n : ℕ // Squarefree n}
abbrev PowerfulNat := {n : ℕ // Powerful n}

private theorem powerful_of_power_split {n a b : ℕ} (h : PowerSplit n (a,b)) :
    Powerful n := by
  refine ⟨?_, fun q hq => ?_⟩
  · rw [h.2.2]
    exact mul_ne_zero (pow_ne_zero _ h.1) (pow_ne_zero _ h.2.1.ne_zero)
  · have := factor_eq_power_split h q
    omega

private def powProdFun (z : PosNat × SqFreeNat) : PowerfulNat :=
  ⟨z.1.1^2*z.2.1^3, powerful_of_power_split ⟨z.1.2,z.2.2,rfl⟩⟩

private theorem powProd_bijective : Function.Bijective powProdFun := by
  refine ⟨?_,?_⟩
  · intro a b hab
    let n := (powProdFun a).1
    have h1 : PowerSplit n (a.1.1,a.2.1) := ⟨a.1.2,a.2.2,rfl⟩
    have h2 : PowerSplit n (b.1.1,b.2.1) := ⟨b.1.2,b.2.2,congrArg Subtype.val hab⟩
    obtain ⟨c,_,hc⟩ := (powerful_iff_unique_square_cube n).mp (powProdFun a).2
    have h := (hc _ h1).trans (hc _ h2).symm
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  · intro n
    obtain ⟨⟨a,b⟩, ha, hb, he⟩ := power_split_exists n.2
    exact ⟨(⟨a,ha⟩,⟨b,hb⟩),Subtype.ext he.symm⟩

noncomputable def powerfulPairs : (PosNat × SqFreeNat) ≃ PowerfulNat :=
  Equiv.ofBijective powProdFun powProd_bijective

private def sqProdFun (z : PosNat × SqFreeNat) : PosNat :=
  ⟨z.1.1^2*z.2.1,mul_ne_zero (pow_ne_zero _ z.1.2) z.2.2.ne_zero⟩

private theorem factor_sqProd (z : PosNat × SqFreeNat) (q : ℕ) :
    (sqProdFun z).1.factorization q = 2*z.1.1.factorization q+z.2.1.factorization q := by
  change (z.1.1^2*z.2.1).factorization q = _
  rw [Nat.factorization_mul (pow_ne_zero _ z.1.2) z.2.2.ne_zero,
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]

private theorem sqProd_bijective : Function.Bijective sqProdFun := by
  refine ⟨?_,?_⟩
  · intro a b h
    have hh (q : ℕ) : 2*a.1.1.factorization q + a.2.1.factorization q =
        2*b.1.1.factorization q + b.2.1.factorization q := by
      rw [← factor_sqProd,← factor_sqProd,h]
    have hab (q : ℕ) :
        a.1.1.factorization q = b.1.1.factorization q ∧
        a.2.1.factorization q = b.2.1.factorization q := by
      have h₁ := a.2.2.natFactorization_le_one q
      have h₂ := b.2.2.natFactorization_le_one q
      have he := hh q
      omega
    exact Prod.ext
      (Subtype.ext (Nat.eq_of_factorization_eq a.1.2 b.1.2 (fun q => (hab q).1)))
      (Subtype.ext (Nat.eq_of_factorization_eq a.2.2.ne_zero b.2.2.ne_zero (fun q => (hab q).2)))
  · intro b
    obtain ⟨c,d,hcd,hd⟩ := exists_sq_mul_squarefree b.1
    have hc : c ≠ 0 := by
      intro h
      apply b.2
      rw [← hcd, h]
      simp
    exact ⟨(⟨c,hc⟩,⟨d,hd⟩), Subtype.ext hcd⟩

noncomputable def squarefreePairs : (PosNat × SqFreeNat) ≃ PosNat :=
  Equiv.ofBijective sqProdFun sqProd_bijective

private theorem sum_sep {I J : Type*} {f : I → ℝ} {g : J → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ j, 0 ≤ g j) :
    Summable (fun z : I × J => f z.1 * g z.2) := by
  apply (summable_prod_of_nonneg (fun z => mul_nonneg (hf0 z.1) (hg0 z.2))).mpr
  refine ⟨fun i => hg.mul_left (f i),?_⟩
  simp_rw [tsum_mul_left]
  exact hf.mul_right _

noncomputable def posZeta (k : ℕ) : ℝ :=
  ∑' n : PosNat, (((n.1 : ℕ) : ℝ)^k)⁻¹

noncomputable def squarefreeDirichlet (k : ℕ) : ℝ :=
  ∑' n : SqFreeNat, (((n.1 : ℕ) : ℝ)^k)⁻¹

noncomputable def powerfulReciprocal : ℝ :=
  ∑' n : PowerfulNat, ((n.1 : ℕ) : ℝ)⁻¹

theorem summable_powerful_reciprocal :
    Summable (fun n : PowerfulNat => ((n.1 : ℕ) : ℝ)⁻¹) := by
  let f (n : PosNat) : ℝ := (((n.1 : ℕ) : ℝ)^2)⁻¹
  let g (n : SqFreeNat) : ℝ := (((n.1 : ℕ) : ℝ)^3)⁻¹
  have hf : Summable f := (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).subtype _
  have hg : Summable g := (Real.summable_nat_pow_inv.mpr (by decide : 1 < 3)).subtype _
  have hs := sum_sep hf hg (fun n => by unfold f; positivity) (fun n => by unfold g; positivity)
  apply powerfulPairs.summable_iff.mp
  convert hs using 1
  ext z
  change (((z.1.1^2*z.2.1^3 : ℕ) : ℝ))⁻¹ = f z.1 * g z.2
  simp [f,g,mul_inv_rev,mul_comm]

theorem powerful_reciprocal_product :
    powerfulReciprocal = posZeta 2 * squarefreeDirichlet 3 := by
  let f (n : PosNat) : ℝ := (((n.1 : ℕ) : ℝ)^2)⁻¹
  let g (n : SqFreeNat) : ℝ := (((n.1 : ℕ) : ℝ)^3)⁻¹
  have hf : Summable f := (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).subtype _
  have hg : Summable g := (Real.summable_nat_pow_inv.mpr (by decide : 1 < 3)).subtype _
  have hs := sum_sep hf hg (fun n => by unfold f; positivity) (fun n => by unfold g; positivity)
  unfold powerfulReciprocal
  rw [← powerfulPairs.tsum_eq]
  have he := hf.tsum_mul_tsum hg hs
  change _ = (∑' n, f n) * (∑' n, g n)
  rw [he]
  apply tsum_congr
  intro z
  change (((z.1.1^2*z.2.1^3 : ℕ) : ℝ))⁻¹ = f z.1 * g z.2
  simp [f,g,mul_inv_rev,mul_comm]

theorem posZeta_three_product :
    posZeta 3 = posZeta 6 * squarefreeDirichlet 3 := by
  let f (n : PosNat) : ℝ := (((n.1 : ℕ) : ℝ)^6)⁻¹
  let g (n : SqFreeNat) : ℝ := (((n.1 : ℕ) : ℝ)^3)⁻¹
  have hf : Summable f := (Real.summable_nat_pow_inv.mpr (by decide : 1 < 6)).subtype _
  have hg : Summable g := (Real.summable_nat_pow_inv.mpr (by decide : 1 < 3)).subtype _
  have hs := sum_sep hf hg (fun n => by unfold f; positivity) (fun n => by unfold g; positivity)
  conv_lhs => unfold posZeta
  rw [← squarefreePairs.tsum_eq]
  have he := hf.tsum_mul_tsum hg hs
  change _ = (∑' n, f n) * (∑' n, g n)
  rw [he]
  apply tsum_congr
  intro z
  change ((((z.1.1^2*z.2.1 : ℕ) : ℝ)^3))⁻¹ = f z.1 * g z.2
  simp [f,g,mul_pow,mul_inv_rev,mul_comm,←pow_mul]

theorem posZeta_pos {k : ℕ} (hk : 1 < k) : 0 < posZeta k := by
  have hh : Summable (fun n : PosNat => (((n.1 : ℕ) : ℝ)^k)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr hk).subtype _
  exact hh.tsum_pos (fun n => by positivity) ⟨1,by decide⟩ (by norm_num)

theorem powerful_reciprocal_value :
    powerfulReciprocal = posZeta 2 * posZeta 3 / posZeta 6 := by
  have h6 : posZeta 6 ≠ 0 := (posZeta_pos (by decide)).ne'
  rw [powerful_reciprocal_product,posZeta_three_product]
  field_simp

#print axioms summable_powerful_reciprocal
#print axioms powerful_reciprocal_value

/-- A stronger summable majorant than the reciprocal, deduced from the same unique factorization. -/
theorem summable_powerful_three_quarters :
    Summable (fun n : PowerfulNat => ((n.1 : ℕ) : ℝ)^(-(3/4):ℝ)) := by
  let f (n : PosNat) : ℝ := ((n.1 : ℕ) : ℝ)^(-(3/2):ℝ)
  let g (n : SqFreeNat) : ℝ := ((n.1 : ℕ) : ℝ)^(-(9/4):ℝ)
  have hf : Summable f := (Real.summable_nat_rpow.mpr (by norm_num : (-(3/2):ℝ) < -1)).subtype _
  have hg : Summable g := (Real.summable_nat_rpow.mpr (by norm_num : (-(9/4):ℝ) < -1)).subtype _
  have hs := sum_sep hf hg (fun n => by unfold f; positivity) (fun n => by unfold g; positivity)
  apply powerfulPairs.summable_iff.mp
  convert hs using 1
  ext z
  change (((z.1.1^2*z.2.1^3 : ℕ) : ℝ))^(-(3/4):ℝ) = f z.1 * g z.2
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul (by positivity) 2, ← Real.rpow_natCast_mul (by positivity) 3]
  norm_num [f,g]

/-- Quantitative reciprocal tail sufficient for the manuscript's dominated-convergence
step. This proves O(Y^-1/4); the sharper O(Y^-1/2) is not needed for that step. -/
theorem powerful_reciprocal_tail (Y : ℝ) (hY : 0 < Y) :
    (∑' n : PowerfulNat, if Y < (n.1 : ℝ) then ((n.1 : ℕ) : ℝ)⁻¹ else 0) ≤
      Y^(-(1/4):ℝ) * (∑' n : PowerfulNat, ((n.1 : ℕ) : ℝ)^(-(3/4):ℝ)) := by
  let f (n : PowerfulNat) : ℝ := if Y < (n.1 : ℝ) then ((n.1 : ℕ) : ℝ)⁻¹ else 0
  let g (n : PowerfulNat) : ℝ := ((n.1 : ℕ) : ℝ)^(-(3/4):ℝ)
  have hf : Summable f := Summable.of_nonneg_of_le
    (fun n => by dsimp [f]; split_ifs <;> positivity)
    (fun n => by dsimp [f]; split_ifs <;> first | exact le_rfl | positivity)
    summable_powerful_reciprocal
  have hfg (n : PowerfulNat) : f n ≤ Y^(-(1/4):ℝ) * g n := by
    by_cases hn : Y < (n.1 : ℝ)
    · have hp : 0 < (n.1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero n.2.1
      have hm := Real.rpow_le_rpow_of_nonpos hY hn.le (by norm_num : (-(1/4):ℝ) ≤ 0)
      have he : ((n.1 : ℕ) : ℝ)⁻¹ = ((n.1 : ℕ) : ℝ)^(-(1/4):ℝ) * g n := by
        unfold g
        rw [← Real.rpow_add hp]
        norm_num [Real.rpow_neg_one]
      simpa only [f,ite_eq_left hn,he] using
        (mul_le_mul_of_nonneg_right hm (show 0 ≤ g n by unfold g; positivity))
    · simpa only [f,ite_eq_right hn] using
        (show 0 ≤ Y^(-(1/4):ℝ) * g n by unfold g; positivity)
  have hsum := Summable.tsum_le_tsum hfg hf (summable_powerful_three_quarters.mul_left
     (Y^(-(1/4):ℝ)))
  rw [tsum_mul_left] at hsum
  exact hsum

theorem posZeta_eq_riemannZeta {k : ℕ} (hk : 1 < k) :
    (posZeta k : ℂ) = riemannZeta (k : ℂ) := by
  rw [posZeta, Complex.ofReal_tsum, zeta_nat_eq_tsum_of_gt_one hk]
  change (∑' n : ↑{n : ℕ | n ≠ 0}, (((((n.1 : ℕ) : ℝ)^k)⁻¹ : ℝ) : ℂ)) =
     ∑' n : ℕ, 1 / (n : ℂ)^k
  rw [_root_.tsum_subtype ({n : ℕ | n ≠ 0} : Set ℕ)
    (fun n : ℕ => ((((n : ℝ)^k)⁻¹ : ℝ) : ℂ))]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n
    have hk0 : k ≠ 0 := by omega
    simp [hk0]
  · simp [hn,one_div]

/-- The real reciprocal sum equals the standard complex zeta ratio after coercion. -/
theorem powerful_reciprocal_riemannZeta :
    (powerfulReciprocal : ℂ) = riemannZeta 2 * riemannZeta 3 / riemannZeta 6 := by
  rw [powerful_reciprocal_value,Complex.ofReal_div,Complex.ofReal_mul]
  rw [posZeta_eq_riemannZeta (by decide),posZeta_eq_riemannZeta (by decide),posZeta_eq_riemannZeta (by decide)]
  norm_num

#print axioms summable_powerful_three_quarters
#print axioms powerful_reciprocal_tail
#print axioms powerful_reciprocal_riemannZeta

/-- The powerful counting function has the elementary square-root bound with an explicit p-series constant. -/
theorem powerful_count_sqrt_bound (B : ℕ) :
    ((powerfulUpTo B).card : ℝ) ≤ Real.sqrt (B : ℝ) *
      (∑' b : ℕ, (b : ℝ)^(-(3/2):ℝ)) := by
  let f (b : ℕ) : ℝ := (b : ℝ)^(-(3/2):ℝ)
  have hf : Summable f := Real.summable_nat_rpow.mpr (by norm_num : (-(3/2):ℝ) < -1)
  have pointwise (b : ℕ) (hb : b ∈ squarefreeUpTo B) :
      (Nat.sqrt (B/b^3) : ℝ) ≤ Real.sqrt (B : ℝ) * f b := by
    have hb0 : b ≠ 0 := (mem_squarefreeUpTo.mp hb).2.ne_zero
    have hbR : 0 < (b : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hb0)
    have hdiv : ((B / b^3 : ℕ) : ℝ) ≤ (B : ℝ) / (b : ℝ)^3 := by
      apply (le_div_iff₀ (pow_pos hbR 3)).mpr
      exact_mod_cast Nat.div_mul_le_self B (b^3)
    have hs (n : ℕ) : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
      apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      exact_mod_cast Nat.sqrt_le' n
    calc
      (Nat.sqrt (B/b^3) : ℝ) ≤ Real.sqrt ((B / b^3 : ℕ) : ℝ) := hs _
      _ ≤ Real.sqrt ((B : ℝ) / (b : ℝ)^3) := Real.sqrt_le_sqrt hdiv
      _ = Real.sqrt (B : ℝ) * f b := by
        rw [Real.sqrt_div (by positivity), div_eq_mul_inv]
        unfold f
        congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hbR.le 3, ← Real.rpow_neg hbR.le]
        norm_num
  rw [powerful_count_squarefree, Nat.cast_sum]
  calc
    (∑ b ∈ squarefreeUpTo B, (Nat.sqrt (B/b^3) : ℝ)) ≤
        ∑ b ∈ squarefreeUpTo B, Real.sqrt (B : ℝ) * f b := Finset.sum_le_sum pointwise
    _ ≤ ∑' b : ℕ, Real.sqrt (B : ℝ) * f b :=
      (hf.mul_left _).sum_le_tsum _ fun b _ => by unfold f; positivity
    _ = _ := tsum_mul_left

#print axioms powerful_count_sqrt_bound

theorem primesAvoiding_card_le (B t : ℕ) : (primesAvoiding B t).card ≤ B := by
  calc
    (primesAvoiding B t).card ≤ (positiveUpTo B).card := by
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hpB,hpp,_⟩ := mem_primesAvoiding.mp hp
      exact mem_positiveUpTo.mpr ⟨hpp.ne_zero,hpB⟩
    _ = B := card_positiveUpTo B

/-- The contribution to the finite count from powerful t>Y is at most
B times the reciprocal tail. -/
theorem finite_count_tail_bound (B : ℕ) (Y : ℝ) (hY : 0 < Y) :
    ((∑ t ∈ (powerfulUpTo B).filter (fun t : ℕ => Y < (t : ℝ)),
      (primesAvoiding (B/t) t).card) : ℝ) ≤
    (B : ℝ) * (Y^(-(1/4):ℝ) * (∑' n : PowerfulNat, ((n.1 : ℕ) : ℝ)^(-(3/4):ℝ))) := by
  classical
  let T := (powerfulUpTo B).filter (fun t : ℕ => Y < (t : ℝ))
  let j : {t // t ∈ T} ↪ PowerfulNat :=
    ⟨fun t => ⟨t.1, (mem_powerfulUpTo.mp (Finset.mem_filter.mp t.2).1).2⟩,
      fun _ _ h => Subtype.ext (congrArg (fun n : PowerfulNat => n.1) h)⟩
  let S := T.attach.map j
  let f (n : PowerfulNat) : ℝ := if Y < (n.1 : ℝ) then ((n.1 : ℕ) : ℝ)⁻¹ else 0
  have hf : Summable f := Summable.of_nonneg_of_le
    (fun n => by dsimp [f]; split_ifs <;> positivity)
    (fun n => by dsimp [f]; split_ifs <;> first | exact le_rfl | positivity)
    summable_powerful_reciprocal
  have hS (n : PowerfulNat) (hn : n ∈ S) : Y < (n.1 : ℝ) := by
    obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp hn
    exact (Finset.mem_filter.mp q.2).2
  have hb (n : PowerfulNat) (hn : n ∈ S) :
      ((primesAvoiding (B/n.1) n.1).card : ℝ) ≤ (B : ℝ) * f n := by
    have hp : 0 < (n.1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero n.2.1
    have hd : ((B/n.1 : ℕ) : ℝ) ≤ (B : ℝ)/(n.1 : ℝ) := by
      apply (le_div_iff₀ hp).mpr
      exact_mod_cast Nat.div_mul_le_self B n.1
    have h1 : ((primesAvoiding (B/n.1) n.1).card : ℝ) ≤ ((B/n.1 : ℕ) : ℝ) := by
      exact_mod_cast primesAvoiding_card_le (B/n.1) n.1
    exact h1.trans (by simpa only [f,ite_eq_left (hS n hn),div_eq_mul_inv] using hd)
  have ht : (∑' n : PowerfulNat, f n) ≤
      Y^(-(1/4):ℝ) * (∑' n : PowerfulNat, ((n.1 : ℕ) : ℝ)^(-(3/4):ℝ)) :=
    powerful_reciprocal_tail Y hY
  calc
    ((∑ t ∈ T, (primesAvoiding (B/t) t).card) : ℝ) =
        ∑ n ∈ S, ((primesAvoiding (B/n.1) n.1).card : ℝ) := by
      simp only [S, Finset.sum_map]
      change (∑ t ∈ T, ((primesAvoiding (B/t) t).card : ℝ)) =
        ∑ t ∈ T.attach, ((primesAvoiding (B/t.1) t.1).card : ℝ)
      exact (Finset.sum_attach T (fun t : ℕ => ((primesAvoiding (B/t) t).card : ℝ))).symm
    _ ≤ ∑ n ∈ S, (B : ℝ) * f n := Finset.sum_le_sum hb
    _ ≤ ∑' n : PowerfulNat, (B : ℝ) * f n :=
      (hf.mul_left _).sum_le_tsum _ (fun n _ => by dsimp [f]; split_ifs <;> positivity)
    _ = (B : ℝ) * ∑' n : PowerfulNat, f n := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)

#print axioms finite_count_tail_bound

open Filter Topology

/-- The cutoff tail discarded at Y=√B vanishes after division by B/log B. -/
theorem normalized_finite_tail_tendsto :
    Tendsto (fun B : ℕ =>
      (∑ t ∈ (powerfulUpTo B).filter (fun t : ℕ => Real.sqrt (B : ℝ) < (t : ℝ)),
        ((primesAvoiding (B/t) t).card : ℝ)) * (Real.log (B : ℝ) / (B : ℝ))) atTop (𝓝 0) := by
  let K : ℝ := ∑' n : PowerfulNat, ((n.1 : ℕ) : ℝ)^(-(3/4):ℝ)
  have hsmall : Tendsto (fun x : ℝ => Real.log x * x^(-(1/8):ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/8)).tendsto_div_nhds_zero
    apply h.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [div_eq_mul_inv, Real.rpow_neg hx]
  have hnat : Tendsto (fun B : ℕ => Real.log (B:ℝ) * (B:ℝ)^(-(1/8):ℝ)) atTop (𝓝 0) :=
    hsmall.comp (tendsto_natCast_atTop_atTop : Tendsto (fun B : ℕ => (B:ℝ)) atTop atTop)
  have hupper :
      Tendsto (fun B : ℕ => K * (Real.log (B:ℝ) * (B:ℝ)^(-(1/8):ℝ))) atTop (𝓝 0) := by
    simpa using hnat.const_mul K
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · filter_upwards [eventually_gt_atTop (1 : ℕ)] with B hB
    have hR : (1:ℝ) < (B:ℝ) := by exact_mod_cast hB
    exact mul_nonneg (Finset.sum_nonneg (fun _ _ => by positivity))
      (div_nonneg (Real.log_pos hR).le (by positivity))
  · filter_upwards [eventually_gt_atTop (1 : ℕ)] with B hB
    have hR : (1:ℝ) < (B:ℝ) := by exact_mod_cast hB
    have hpos : 0 < (B:ℝ) := by linarith
    have hpow : (Real.sqrt (B:ℝ))^(-(1/4):ℝ) = (B:ℝ)^(-(1/8):ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hpos.le]
      norm_num
    have hb := finite_count_tail_bound B (Real.sqrt (B : ℝ)) (Real.sqrt_pos.2 hpos)
    rw [hpow] at hb
    have hs := mul_le_mul_of_nonneg_right hb (div_nonneg (Real.log_pos hR).le hpos.le)
    refine hs.trans_eq ?_
    change ((B:ℝ) * ((B:ℝ)^(-(1/8):ℝ) * K)) * (Real.log (B:ℝ) / (B:ℝ)) = _
    field_simp [hpos.ne']

#print axioms normalized_finite_tail_tendsto

end A119251



/-! Inversion of the counting asymptotic in A119251. Only the forward
counting asymptotic itself is assumed. -/
namespace A119251Inversion
open Filter Asymptotics
open scoped Topology

/-- An unbounded enumeration satisfying n ∼ C a(n)/log a(n) satisfies
a(n) ∼ n log n/C.  This is a general asymptotic inversion theorem. -/
theorem invert_X_div_log {A : Nat → ℝ} {C : ℝ} (hC : 0<C)
    (hA : Tendsto A atTop atTop)
    (h : (fun n : Nat => (n : ℝ)) ~[atTop] (fun n => C*A n / Real.log (A n))) :
    A ~[atTop] (fun n => (n : ℝ) * Real.log (n : ℝ) / C) := by
  obtain ⟨phi,hphi,hnphi⟩ := h.exists_eq_mul
  have hlogA := Real.tendsto_log_atTop.comp hA
  have hlogPhi : Tendsto (fun n => Real.log (phi n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.continuousAt_log (one_ne_zero : (1:ℝ)≠0)).tendsto.comp hphi
  have hg : Tendsto (fun n => (Real.log (phi n) + Real.log C) / Real.log (A n)) atTop (𝓝 0) :=
    (hlogPhi.add tendsto_const_nhds).div_atTop hlogA
  have hll : Tendsto (fun n => Real.log (Real.log (A n)) / Real.log (A n)) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto hlogA).tendsto_div_nhds_zero
  have hnAT : Tendsto (fun n : Nat => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hApos : ∀ᶠ n in atTop, 1 < A n := hA.eventually_gt_atTop 1
  have hnpos : ∀ᶠ n : Nat in atTop, (1:ℝ)<(n:ℝ) := hnAT.eventually_gt_atTop 1
  have hphipos : ∀ᶠ n in atTop, 0 < phi n :=
    hphi.eventually (lt_mem_nhds (show (0:ℝ)<1 by norm_num))
  have hlogRatio : Tendsto (fun n : Nat => Real.log (n:ℝ) / Real.log (A n)) atTop (𝓝 1) := by
    have hcombine : Tendsto (fun n =>
        (Real.log (phi n) + Real.log C) / Real.log (A n) + 1
          - Real.log (Real.log (A n)) / Real.log (A n)) atTop (𝓝 1) := by
      simpa using (hg.add (tendsto_const_nhds (x:=(1:ℝ)))).sub hll
    refine hcombine.congr' ?_
    filter_upwards [hnphi,hApos,hphipos] with n he hA1 hp
    have hAn : A n ≠ 0 := by linarith
    have hlAn := (Real.log_pos hA1).ne'
    have hlog : Real.log (n:ℝ) =
          Real.log (phi n) + Real.log C + Real.log (A n) - Real.log (Real.log (A n)) := by
      calc
        Real.log (n:ℝ) = Real.log (phi n * (C*A n / Real.log (A n))) := congrArg Real.log he
        _ = _ := by
          rw [Real.log_mul hp.ne' (div_ne_zero (mul_ne_zero hC.ne' hAn) hlAn),
              Real.log_div (mul_ne_zero hC.ne' hAn) hlAn,Real.log_mul hC.ne' hAn]
          ring
    rw [hlog]
    field_simp
  have hh : Tendsto (fun n : Nat => (phi n * (Real.log (n:ℝ) / Real.log (A n)))⁻¹) atTop (𝓝 1) := by
    simpa using (hphi.mul hlogRatio).inv₀ (by norm_num : (1:ℝ)*(1:ℝ)≠0)
  apply isEquivalent_of_tendsto_one
  refine hh.congr' ?_
  filter_upwards [hnphi,hApos,hnpos,hphipos] with n he hA1 hn1 hp
  have hA0 : A n ≠ 0 := by linarith
  have hlA := (Real.log_pos hA1).ne'
  have hln := (Real.log_pos hn1).ne'
  have hp0 := hp.ne'
  change (phi n * (Real.log (n:ℝ) / Real.log (A n)))⁻¹ =
      A n / ((n:ℝ)*Real.log (n:ℝ)/C)
  have hra : (n:ℝ)*Real.log (n:ℝ)/C =
      (phi n * (Real.log (n:ℝ) / Real.log (A n)))* A n := by
    calc
      (n:ℝ)*Real.log (n:ℝ)/C =
          (phi n * (C*A n / Real.log (A n)))*Real.log (n:ℝ)/C := congrArg (fun z : ℝ => z*Real.log (n:ℝ)/C) he
      _ = _ := by field_simp
  rw [hra]
  field_simp

/-- Inclusive natural counting function for any predicate. -/
noncomputable def countUpTo (P : Nat → Prop) (n : Nat) : Nat := by
  classical
  exact Nat.count P (n+1)

/-- One-based increasing enumeration for any infinite set of naturals. -/
noncomputable def enumerate (P : Nat → Prop) (n : Nat) : Nat :=
  Nat.nth P (n-1)

theorem countUpTo_enumerate {P : Nat → Prop} (hP : (Set.ofPred P).Infinite)
    {n : Nat} (hn : 0<n) : countUpTo P (enumerate P n) = n := by
  classical
  have hh := Nat.count_nth_succ_of_infinite (p:=P) hP (n-1)
  simpa [countUpTo,enumerate,show n-1+1=n by omega] using hh

theorem enumerate_tendsto_atTop {P : Nat → Prop} (hP : (Set.ofPred P).Infinite) :
    Tendsto (enumerate P) atTop atTop := by
  have hh : Tendsto (fun n : Nat => n-1) atTop atTop := by
    refine tendsto_atTop.2 (fun m => ?_)
    exact eventually_atTop.2 ⟨m+1,fun b hb => by omega⟩
  exact tendsto_atTop_mono (fun n => Nat.le_nth (p:=P) (n:=n-1) (fun hf => (hP hf).elim)) hh

/-- Inverting the exact counting hypothesis in the A119251 manuscript.  The
predicate is generic, so this applies directly to its OneSimple predicate. -/
theorem counting_asymptotic_to_enumeration {P : Nat → Prop}
    (hP : (Set.ofPred P).Infinite) {C : ℝ} (hC : 0<C)
    (hCount : (fun x : Nat => (countUpTo P x : ℝ)) ~[atTop]
      (fun x : Nat => C*(x:ℝ) / Real.log (x:ℝ))) :
    (fun n : Nat => (enumerate P n : ℝ)) ~[atTop]
      (fun n : Nat => (n:ℝ)*Real.log (n:ℝ)/C) := by
  have hAT := enumerate_tendsto_atTop hP
  have hComp := hCount.comp_tendsto hAT
  have he : (fun n : Nat => (countUpTo P (enumerate P n) : ℝ)) =ᶠ[atTop] fun n => (n:ℝ) := by
    filter_upwards [eventually_gt_atTop (0:Nat)] with n hn
    rw [countUpTo_enumerate hP hn]
  have hCast : Tendsto (fun n : Nat => (enumerate P n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hAT
  exact invert_X_div_log hC hCast (hComp.congr_left he)

#print axioms invert_X_div_log
#print axioms countUpTo_enumerate
#print axioms counting_asymptotic_to_enumeration
end A119251Inversion



namespace A119251

private theorem simple_prime {p : Nat} (hp : p.Prime) : OneSimple p := by
  refine ⟨hp.ne_zero,⟨p,⟨hp,by simp [hp.factorization]⟩,?_⟩⟩
  intro q hq
  by_contra hne
  have he : p.factorization q=0 := by
    simp [hp.factorization,hne]
  have ho := hq.2
  omega

theorem oneSimple_infinite : (Set.ofPred OneSimple).Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro b
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (b+1)
  exact ⟨p,simple_prime hpr,by omega⟩

open Filter Asymptotics
open scoped Topology

/-- For the exact A119251 predicate, the increasing enumeration follows from
the forward counting asymptotic. -/
theorem enumeration_from_counting {C : ℝ} (hC : 0<C)
    (hCount : (fun x : Nat => (A119251Inversion.countUpTo OneSimple x : ℝ)) ~[atTop]
      (fun x : Nat => C*(x:ℝ) / Real.log (x:ℝ))) :
    (fun n : Nat => (A119251Inversion.enumerate OneSimple n : ℝ)) ~[atTop]
      (fun n : Nat => (n:ℝ)*Real.log (n:ℝ)/C) :=
  A119251Inversion.counting_asymptotic_to_enumeration oneSimple_infinite hC hCount

#print axioms oneSimple_infinite
#print axioms enumeration_from_counting

end A119251





open Filter Finset Asymptotics
open scoped Topology

namespace Arithmos.Analytic436

/-- Count the actual primes in a fixed reduced residue class, including the right endpoint. -/
noncomputable def countAP (a q : ℕ) (x : ℝ) : ℝ :=
  ((Ioc 0 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ p ≡ a [MOD q])).card

theorem countAP_normalized {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    Tendsto (fun x : ℝ => countAP a q x * Real.log x / x) atTop
      (𝓝 ((q.totient : ℝ)⁻¹)) := by
  simpa [countAP] using Nat.tendsto_card_prime_modEq_mul_log_div_atTop ha

private theorem logScale (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ => Real.log x / Real.log (c*x)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun x : ℝ => Real.log c / Real.log x) atTop (𝓝 0) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => Real.log c) atTop (𝓝 (Real.log c))).div_atTop Real.tendsto_log_atTop
  have h1 : Tendsto (fun x : ℝ => (1 + Real.log c / Real.log x)⁻¹) atTop (𝓝 1) := by
    have hh : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa using (hh.add h0).inv₀ (by norm_num : (1:ℝ)+0 ≠ 0)
  apply h1.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hl := (Real.log_pos hx).ne'
  rw [Real.log_mul hc.ne' hx0.ne']
  by_cases h : Real.log c + Real.log x = 0
  · have he : 1 + Real.log c / Real.log x = 0 := by
      have eh : Real.log c / Real.log x = -1 := (div_eq_iff hl).2 (by linarith)
      rw [eh]
      norm_num
    simp [h,he]
  · field_simp [add_comm, h]; ring

theorem countAP_scaled {q a : ℕ} [NeZero q] (ha : a.Coprime q)
    (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ => countAP a q (c*x) * Real.log x / x) atTop
      (𝓝 (c / (q.totient : ℝ))) := by
  have ht : Tendsto (fun x : ℝ => c*x) atTop atTop :=
    tendsto_id.const_mul_atTop hc
  have H := (((countAP_normalized ha).comp ht).mul (logScale c hc)).const_mul c
  simp only [mul_one,div_eq_mul_inv] at H ⊢
  apply H.congr'
  filter_upwards [eventually_gt_atTop (max 1 (1/c))] with x hx
  have hx0 : 0 < x := lt_trans (by simp) hx
  have hx1 : 1/c < x := (le_max_right _ _).trans_lt hx
  have hcx : 1 < c*x := by
    calc 1 = c*(1/c) := by field_simp
         _ < c*x := mul_lt_mul_of_pos_left hx1 hc
  have hlog := (Real.log_pos hcx).ne'
  change c * ((countAP a q (c*x) * Real.log (c*x) / (c*x)) *
    (Real.log x / Real.log (c*x))) = _
  field_simp

/-- Exact fixed-AP interval main term needed in the finite-congruence stage of A316348. -/
theorem countAP_interval {q a : ℕ} [NeZero q] (ha : a.Coprime q)
    (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun x : ℝ => (countAP a q ((1+ε)*x) - countAP a q x) * Real.log x / x)
      atTop (𝓝 (ε / (q.totient : ℝ))) := by
  have H := (countAP_scaled ha (1+ε) (by linarith)).sub (countAP_normalized ha)
  convert H using 1
  · ext x
    ring
  · simp [div_eq_mul_inv]; ring

theorem actualPNT :
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop] fun x => x / Real.log x :=
  Nat.isEquivalent_primeCounting

theorem actualEventualPrimeWindow {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ (p:ℝ) ∈ Set.Ioc x ((1+ε)*x) :=
  Nat.eventually_exists_prime_mem_Ioc he

#print axioms Arithmos.Analytic436.countAP_interval
#print axioms Arithmos.Analytic436.actualPNT
#print axioms Arithmos.Analytic436.actualEventualPrimeWindow
end Arithmos.Analytic436

namespace Arithmos.Analytic436

theorem prime_normalized :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x) atTop (𝓝 1) := by
  have hz : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x h
    exact div_ne_zero (by linarith) (Real.log_pos h).ne'
  have H := (isEquivalent_iff_tendsto_one hz).mp actualPNT
  apply H.congr
  intro x
  simp [Pi.div_apply, div_div_eq_mul_div]

theorem prime_scaled (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊c*x⌋₊ : ℝ) * Real.log x / x) atTop (𝓝 c) := by
  have ht : Tendsto (fun x : ℝ => c*x) atTop atTop := tendsto_id.const_mul_atTop hc
  have H := ((prime_normalized.comp ht).mul (logScale c hc)).const_mul c
  simp only [mul_one] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (max 1 (1/c))] with x hx
  have hx0 : 0 < x := lt_trans (by simp) hx
  have hcx : 1 < c*x := by
    calc 1 = c*(1/c) := by field_simp
         _ < c*x := mul_lt_mul_of_pos_left ((le_max_right _ _).trans_lt hx) hc
  have hlog := (Real.log_pos hcx).ne'
  change c * (((Nat.primeCounting ⌊c*x⌋₊ : ℝ) * Real.log (c*x) / (c*x)) *
    (Real.log x / Real.log (c*x))) = _
  field_simp

/-- Fixed powerful factor: exclude a specified finite set of primes dividing the cofactor. -/
noncomputable def truncatedPrimeCount (E : Finset ℕ) (x : ℝ) : ℝ :=
  ((Nat.primesLE ⌊x⌋₊) \ E).card

theorem prime_excluding_finite_scaled (E : Finset ℕ) (hE : ∀ p ∈ E, Nat.Prime p)
    (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ => truncatedPrimeCount E (c*x) * Real.log x / x) atTop (𝓝 c) := by
  have hg : Tendsto (fun x : ℝ => (E.card : ℝ) * Real.log x / x) atTop (𝓝 0) := by
    have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul (E.card : ℝ)
    simpa [mul_div_assoc] using h
  have H := (prime_scaled c hc).sub hg
  rw [sub_zero] at H
  apply H.congr'
  let B : ℕ := E.sup id
  have ht : Tendsto (fun x : ℝ => c*x) atTop atTop := tendsto_id.const_mul_atTop hc
  filter_upwards [ht.eventually (eventually_ge_atTop (B:ℝ))] with x hx
  have hsub : E ⊆ Nat.primesLE ⌊c*x⌋₊ := by
    intro p hp
    have hb : p ≤ B := Finset.le_sup (f := id) hp
    have hp' : (p : ℝ) ≤ c*x := (by exact_mod_cast hb : (p : ℝ) ≤ B).trans hx
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (le_trans (by positivity : (0:ℝ) ≤ (B:ℝ)) hx)).2 hp', hE p hp⟩
  rw [truncatedPrimeCount, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_mono hsub), Nat.primesLE_card_eq_primeCounting]
  ring

#print axioms Arithmos.Analytic436.prime_excluding_finite_scaled
end Arithmos.Analytic436

namespace Arithmos.Analytic436

/-- A119251: normalized head term for a fixed positive cofactor. -/
noncomputable def powerfulHead (x : ℝ) (t : ℕ) : ℝ :=
  if (t : ℝ)^2 ≤ x then
    truncatedPrimeCount t.primeFactors ((t : ℝ)⁻¹*x) * Real.log x / x
  else 0

theorem powerfulHead_pointwise {t : ℕ} (ht : 0 < t) :
    Tendsto (fun x : ℝ => powerfulHead x t) atTop (𝓝 (t : ℝ)⁻¹) := by
  have H := prime_excluding_finite_scaled t.primeFactors
    (fun p hp => (Nat.mem_primeFactors.mp hp).1)
    (t : ℝ)⁻¹ (by exact inv_pos.mpr (by exact_mod_cast ht))
  apply H.congr'
  filter_upwards [eventually_ge_atTop ((t : ℝ)^2)] with x hx
  simp [powerfulHead,hx]

/-- Tannery bridge for the powerful cofactor sum. Summability and domination are
    explicit obligations, so this is not the asymptotic of the full count. -/
theorem powerfulHead_tannery (P : ℕ → Prop) (hP : ∀ t, P t → 0<t)
    (g : {t : ℕ // P t} → ℝ) (hs : Summable g)
    (hb : ∀ᶠ x : ℝ in atTop, ∀ t : {t : ℕ // P t},
      ‖powerfulHead x t.val‖ ≤ g t) :
    Tendsto (fun x : ℝ => ∑' t : {t : ℕ // P t}, powerfulHead x t.val) atTop
      (𝓝 (∑' t : {t : ℕ // P t}, (t.val : ℝ)⁻¹)) := by
  exact tendsto_tsum_of_dominated_convergence hs
    (fun t => powerfulHead_pointwise (hP t.val t.property)) hb

#print axioms Arithmos.Analytic436.powerfulHead_pointwise
#print axioms Arithmos.Analytic436.powerfulHead_tannery
end Arithmos.Analytic436

namespace Arithmos.Analytic436

theorem powerfulHead_uniform :
    ∀ᶠ x : ℝ in atTop, ∀ t : ℕ, 0 < t → ‖powerfulHead x t‖ ≤ 4 / (t:ℝ) := by
  have HE : ∀ᶠ y : ℝ in atTop, (Nat.primeCounting ⌊y⌋₊ : ℝ) * Real.log y / y < 2 :=
    prime_normalized.eventually (eventually_lt_nhds (by norm_num : (1:ℝ)<2))
  obtain ⟨B,hB⟩ := eventually_atTop.1 HE
  let A := max 2 B
  have hA : 0 < A := lt_of_lt_of_le (by norm_num) (le_max_left 2 B)
  filter_upwards [eventually_ge_atTop (A^2)] with x hx t ht
  have htR : 0 < (t:ℝ) := by exact_mod_cast ht
  have hxR : 0 < x := (pow_pos hA 2).trans_le hx
  rw [powerfulHead]
  split
  next h =>
    let y := (t:ℝ)⁻¹*x
    have hyE : y = x/(t:ℝ) := by dsimp [y]; ring
    have hyP : 0 < y := by rw [hyE]; positivity
    have hyT : (t:ℝ) ≤ y := by rw [hyE]; exact (le_div_iff₀ htR).2 (by nlinarith only [h])
    have hxy : x ≤ y^2 := by
      have he : x=y*(t:ℝ) := by rw [hyE]; field_simp
      calc x = y*(t:ℝ) := he
           _ ≤ y^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hyT hyP.le
    have hyA : A ≤ y := by
      by_contra! hn
      have HH := pow_lt_pow_left₀ hn hyP.le (by decide : 2≠0)
      exact (not_le_of_gt HH) (hx.trans hxy)
    have hyB : B ≤ y := (le_max_right _ _).trans hyA
    have hy1 : 1 < y := (by norm_num : (1:ℝ)<2).trans_le ((le_max_left 2 B).trans hyA)
    have hx1 : 1 < x := (by norm_num : (1:ℝ)<(2:ℝ)^2).trans_le
      ((pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (le_max_left 2 B) 2).trans hx)
    have hlx : 0 ≤ Real.log x := (Real.log_pos hx1).le
    have hly : 0 < Real.log y := Real.log_pos hy1
    have hlog : Real.log x ≤ 2 * Real.log y := by
      have h' := Real.log_le_log hxR hxy
      rwa [Real.log_pow, Nat.cast_ofNat] at h'
    have hcπ : truncatedPrimeCount t.primeFactors y ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) := by
      rw [truncatedPrimeCount,← Nat.primesLE_card_eq_primeCounting]
      exact_mod_cast Finset.card_le_card (Finset.sdiff_subset :
        Nat.primesLE ⌊y⌋₊ \ t.primeFactors ⊆ Nat.primesLE ⌊y⌋₊)
    change ‖truncatedPrimeCount t.primeFactors y * Real.log x / x‖ ≤ _
    have hnon : 0 ≤ truncatedPrimeCount t.primeFactors y := by unfold truncatedPrimeCount; positivity
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hnon hlx) hxR.le)]
    have hbπ := (div_lt_iff₀ hyP).mp (hB y hyB)
    apply (div_le_div_iff₀ hxR htR).2
    have hcount : truncatedPrimeCount t.primeFactors y * Real.log x ≤ 4*y := by
      calc _ ≤ ((Nat.primeCounting ⌊y⌋₊ : ℝ) * (2*Real.log y)) :=
             mul_le_mul hcπ hlog hlx (by positivity)
           _ ≤ _ := by nlinarith only [hbπ]
    have hey : y * (t:ℝ) = x := by rw [hyE]; field_simp
    calc truncatedPrimeCount t.primeFactors y * Real.log x * (t:ℝ)
         ≤ (4*y)*(t:ℝ) := mul_le_mul_of_nonneg_right hcount htR.le
       _ = 4*x := by rw [mul_assoc,hey]
  next h =>
    simp only [norm_zero]
    exact div_nonneg (by norm_num) htR.le

theorem powerfulHead_limit_of_reciprocal_summable (P : ℕ → Prop) (hP : ∀ t, P t → 0<t)
    (hs : Summable (fun t : {t : ℕ // P t} => (t.val : ℝ)⁻¹)) :
    Tendsto (fun x : ℝ => ∑' t : {t : ℕ // P t}, powerfulHead x t.val) atTop
      (𝓝 (∑' t : {t : ℕ // P t}, (t.val : ℝ)⁻¹)) := by
  apply powerfulHead_tannery P hP (fun t => 4*(t.val : ℝ)⁻¹) (hs.mul_left 4)
  filter_upwards [powerfulHead_uniform] with x hx t
  simpa only [div_eq_mul_inv] using hx t.val (hP t.val t.property)

#print axioms Arithmos.Analytic436.powerfulHead_uniform
#print axioms Arithmos.Analytic436.powerfulHead_limit_of_reciprocal_summable
end Arithmos.Analytic436

namespace A119251
open Filter Asymptotics Finset
open scoped Topology BigOperators
open Arithmos.Analytic436

private theorem trunc_agreement (B t : ℕ) (ht : 0 < t) :
    truncatedPrimeCount t.primeFactors ((t : ℝ)⁻¹ * (B : ℝ)) =
      ((primesAvoiding (B/t) t).card : ℝ) := by
  rw [truncatedPrimeCount, ← div_eq_inv_mul, Nat.floor_div_natCast, Nat.floor_natCast]
  have hs : Nat.primesLE (B/t) \ t.primeFactors = primesAvoiding (B/t) t := by
    ext p
    simp only [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primeFactors, mem_primesAvoiding]
    constructor
    · rintro ⟨⟨hb,hp⟩, hn⟩
      exact ⟨hb,hp,fun hd => hn ⟨hp,hd,ht.ne'⟩⟩
    · rintro ⟨hb,hp,hn⟩
      exact ⟨⟨hb,hp⟩,fun hd => hn hd.2.1⟩
  rw [hs]

private theorem head_sum (B : ℕ) :
    (∑' t : PowerfulNat, powerfulHead (B : ℝ) t.val) =
    ∑ t ∈ (powerfulUpTo B).filter (fun t : ℕ => (t : ℝ)^2 ≤ (B : ℝ)),
      ((primesAvoiding (B/t) t).card : ℝ) * (Real.log (B : ℝ) / (B : ℝ)) := by
  classical
  let s := (powerfulUpTo B).filter (fun t : ℕ => (t : ℝ)^2 ≤ (B : ℝ))
  have hs : ∀ t ∈ s, Powerful t := fun t ht =>
    (mem_powerfulUpTo.mp (mem_filter.mp ht).1).2
  calc
    _ = ∑ t ∈ s.subtype Powerful, powerfulHead (B : ℝ) t.val := by
      apply tsum_eq_sum
      intro t ht
      rw [mem_subtype] at ht
      have hcut : ¬ (t.val : ℝ)^2 ≤ (B : ℝ) := by
        intro hc
        apply ht
        have ht1 : (1 : ℝ) ≤ (t.val : ℝ) := by
          exact_mod_cast (Nat.succ_le_of_lt (Nat.pos_of_ne_zero t.property.1))
        have htB : t.val ≤ B := by
          exact_mod_cast (show (t.val : ℝ) ≤ (B : ℝ) by nlinarith)
        exact mem_filter.mpr ⟨mem_powerfulUpTo.mpr ⟨htB,t.property⟩,hc⟩
      simp [powerfulHead,hcut]
    _ = ∑ t ∈ s, powerfulHead (B : ℝ) t :=
      Finset.sum_subtype_of_mem _ hs
    _ = _ := by
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [powerfulHead, ite_eq_left (mem_filter.mp ht).2,
        trunc_agreement B t (Nat.pos_of_ne_zero (hs t ht).1), mul_div_assoc]

private theorem count_split (B : ℕ) :
    ((oneSimpleUpTo B).card : ℝ) * (Real.log (B : ℝ) / (B : ℝ)) =
    (∑' t : PowerfulNat, powerfulHead (B : ℝ) t.val) +
      (∑ t ∈ (powerfulUpTo B).filter (fun t : ℕ => Real.sqrt (B : ℝ) < (t : ℝ)),
        ((primesAvoiding (B/t) t).card : ℝ)) * (Real.log (B : ℝ) / (B : ℝ)) := by
  classical
  rw [finite_count, Nat.cast_sum, head_sum, ← Finset.sum_mul, ← add_mul]
  congr 1
  have htail : (powerfulUpTo B).filter (fun t : ℕ => Real.sqrt (B : ℝ) < (t : ℝ)) =
      (powerfulUpTo B).filter (fun t : ℕ => ¬ (t : ℝ)^2 ≤ (B : ℝ)) := by
    ext t
    simp only [Finset.mem_filter, not_le]
    rw [Real.sqrt_lt (by positivity : (0 : ℝ) ≤ B) (by positivity : (0 : ℝ) ≤ t)]
  rw [htail, Finset.sum_filter_add_sum_filter_not]

theorem exact_count_limit :
    Tendsto (fun B : ℕ => ((oneSimpleUpTo B).card : ℝ) * (Real.log (B : ℝ) / (B : ℝ)))
      atTop (𝓝 (posZeta 2 * posZeta 3 / posZeta 6)) := by
  have hh := (powerfulHead_limit_of_reciprocal_summable Powerful
    (fun _ ht => Nat.pos_of_ne_zero ht.1) summable_powerful_reciprocal).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hh' : Tendsto (fun B : ℕ => ∑' t : PowerfulNat, powerfulHead (B : ℝ) t.val)
      atTop (𝓝 powerfulReciprocal) := hh
  rw [powerful_reciprocal_value] at hh'
  have hs := hh'.add normalized_finite_tail_tendsto
  rw [add_zero] at hs
  exact hs.congr (fun B => (count_split B).symm)

theorem exact_count_asymptotic :
    (fun B : ℕ => (A119251Inversion.countUpTo OneSimple B : ℝ)) ~[atTop]
      (fun B : ℕ => (posZeta 2 * posZeta 3 / posZeta 6) * (B : ℝ) / Real.log (B : ℝ)) := by
  let C := posZeta 2 * posZeta 3 / posZeta 6
  have hC : 0 < C := div_pos (mul_pos (posZeta_pos (by decide)) (posZeta_pos (by decide)))
    (posZeta_pos (by decide))
  apply isEquivalent_of_tendsto_one
  have hh := exact_count_limit.div_const C
  rw [div_self hC.ne'] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with B hB
  have hBR : (1 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have heq : A119251Inversion.countUpTo OneSimple B = (oneSimpleUpTo B).card := by
    classical
    exact Nat.count_eq_card_filter_range OneSimple (B+1)
  rw [Pi.div_apply, heq]
  change _ = _ / (C * (B : ℝ) / Real.log (B : ℝ))
  field_simp [hC.ne', show (B : ℝ) ≠ 0 by linarith, (Real.log_pos hBR).ne']

theorem exact_enumeration_asymptotic :
    (fun n : ℕ => (A119251Inversion.enumerate OneSimple n : ℝ)) ~[atTop]
      (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ) * (posZeta 6 / (posZeta 2 * posZeta 3))) := by
  have h2 := posZeta_pos (k:=2) (by decide)
  have h3 := posZeta_pos (k:=3) (by decide)
  have h6 := posZeta_pos (k:=6) (by decide)
  have ha := enumeration_from_counting (div_pos (mul_pos h2 h3) h6) exact_count_asymptotic
  apply ha.congr_right
  exact Filter.Eventually.of_forall (fun n => by
    field_simp [h2.ne', h3.ne', h6.ne'])

theorem exact_constant_literal :
    ((posZeta 6 / (posZeta 2 * posZeta 3) : ℝ) : ℂ) =
      riemannZeta 6 / (riemannZeta 2 * riemannZeta 3) := by
  push_cast
  rw [posZeta_eq_riemannZeta (by decide), posZeta_eq_riemannZeta (by decide),
    posZeta_eq_riemannZeta (by decide)]
  norm_num

/-- Counting natural inputs with value at most the real cutoff. -/
theorem exact_real_cutoff_asymptotic :
    (fun x : ℝ => (A119251Inversion.countUpTo OneSimple ⌊x⌋₊ : ℝ)) ~[atTop]
      (fun x : ℝ => (posZeta 2 * posZeta 3 / posZeta 6) * x / Real.log x) := by
  have hf := isEquivalent_nat_floor (R:=ℝ)
  have hl := hf.log (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  have hc : (fun _ : ℝ => (posZeta 2 * posZeta 3 / posZeta 6)) ~[atTop]
      (fun _ : ℝ => (posZeta 2 * posZeta 3 / posZeta 6)) := IsEquivalent.refl
  exact (exact_count_asymptotic.comp_tendsto (tendsto_nat_floor_atTop (α:=ℝ))).trans
    ((hc.mul hf).div hl)

#print axioms exact_real_cutoff_asymptotic
#print axioms exact_count_limit
#print axioms exact_count_asymptotic
#print axioms exact_enumeration_asymptotic
#print axioms exact_constant_literal
end A119251
