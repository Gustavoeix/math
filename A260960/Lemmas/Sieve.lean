import Lemmas.Algebra

namespace Sun
open Finset
open scoped Classical

/-- Multiply the positive symmetric weights by H+1 to avoid division. -/
noncomputable def weight (p A H : ℕ) (E : Finset ℕ) (t : ℕ) :=
  if ∀ q ∈ E, Pass p A t q then 2*(H+1-t) else 0

noncomputable def mass (p A H : ℕ) (E : Finset ℕ) :=
  ∑ t ∈ Icc 1 H, weight p A H E t

noncomputable def loss (p A H : ℕ) (E : Finset ℕ) :=
  ∑ q ∈ Q p \ E, ∑ t ∈ Icc 1 H, if Pass p A t q then 0 else weight p A H E t

theorem union_bound {p A H : ℕ} (E : Finset ℕ)
    (bad : ¬ ∃ t, 0 < t ∧ t ≤ H ∧ ∀ q ∈ Q p, Pass p A t q) :
    mass p A H E ≤ loss p A H E := by
  unfold loss mass
  rw [sum_comm]
  apply sum_le_sum
  intro t ht
  by_cases pass : ∀ q ∈ E, Pass p A t q
  · have notall : ¬ ∀ q ∈ Q p, Pass p A t q :=
      fun h => bad ⟨t,(mem_Icc.mp ht).1,(mem_Icc.mp ht).2,h⟩
    push_neg at notall
    obtain ⟨q,hq,hf⟩ := notall
    have mem : q ∈ Q p \ E := mem_sdiff.mpr ⟨hq,fun h => hf (pass q h)⟩
    exact le_trans (by rw [if_neg hf] : weight p A H E t ≤
      if Pass p A t q then 0 else weight p A H E t)
      (single_le_sum (f := fun q => if Pass p A t q then 0 else weight p A H E t)
        (fun _ _ => Nat.zero_le _) mem)
  · rw [weight, if_neg pass]
    exact Nat.zero_le _

/-- Two missing discrepancy estimates, cleared of denominators. u/v normalizes
the core (including H+1), d/D bounds the remaining density from below,
and B/D bounds the sum of the complementary main coefficients at this density.
a/b is any rational upper bound for sqrt p. -/
def Estimate (p A H W D d B : ℕ) : Prop :=
  ∃ E ⊆ Q p, ∃ u v : ℕ, 0 < u ∧ 0 < v ∧
    ∀ a b : ℕ, 0 < b → p*b^2 ≤ a^2 →
      u*H*b ≤ v*mass p A H E*b + u*(W-1)*a ∧
      v*loss p A H E*b*D + v*mass p A H E*b*d ≤
        v*mass p A H E*b*D + u*W*B*a

theorem rational_gap {p H n d : ℕ} (h : Beats p H n d) :
    ∃ a b : ℕ, 0 < b ∧ p*b^2 ≤ a^2 ∧ n*a < H*d*b := by
  unfold Beats at h
  rw [← mul_pow] at h
  by_cases hn : n = 0
  · subst n
    refine ⟨p+1,1,by decide,by nlinarith,?_⟩
    rw [zero_mul,mul_one]
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz] at h
    simp at h
  have pos : 0 < H*d := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz] at h
    simp at h
  generalize H*d = x at *
  refine ⟨x^2+p*n^2,2*x*n,Nat.mul_pos (by omega) (by omega),?_,?_⟩
  · nlinarith only [sq_nonneg ((x:ℤ)^2-p*n^2), Nat.mul_le_mul h.le h.le]
  · nlinarith only [Nat.mul_lt_mul_of_pos_left h (show 0 < n by omega)]

theorem sieve {p A H W D d B : ℕ} (est : Estimate p A H W D d B)
    (cut : Beats p H ((W-1)*d+W*B) d) :
    ∃ t, 0 < t ∧ t ≤ H ∧ ∀ q ∈ Q p, Pass p A t q := by
  obtain ⟨E,_,u,v,hu,_,bounds⟩ := est
  obtain ⟨a,b,hb,r,strict⟩ := rational_gap cut
  obtain ⟨c,l⟩ := bounds a b hb r
  by_contra bad
  have un := Nat.mul_le_mul_right D (Nat.mul_le_mul_right b
    (Nat.mul_le_mul_left v (union_bound E bad)))
  have aux : v*mass p A H E*b*d ≤ u*W*B*a := by omega
  nlinarith only [Nat.mul_le_mul_right d c,aux,Nat.mul_lt_mul_of_pos_left strict hu]

def dataFor (k : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let j := core k
  let z := density ((primes.take k).drop j)
  if j=k then (2^j,1,1,0) else (2^j,z.2,z.1,(k-j-1)*z.2+z.1)

theorem coefficient_identity : ∀ k : Fin 42,
    let z := dataFor k
    coeff k = ((z.1-1)*z.2.2.1+z.1*z.2.2.2,z.2.2.1) := by decide +kernel

def CharacterBounds : Prop :=
  ∀ p A H : ℕ, p.Prime → 60 < p → NR p A → 0 < H → 2*H < p →
    let k := (Q p).card
    let z := dataFor k
    (k < 42 → Estimate p A H z.1 z.2.1 z.2.2.1 z.2.2.2) ∧
    Estimate p A H (2^k) 1 1 0

end Sun
