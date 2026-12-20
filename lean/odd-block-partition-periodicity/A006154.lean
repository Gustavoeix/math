import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.GroupTheory.Exponent
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-! Eventual-periodicity certificate for the odd-block coefficient recurrence. -/

namespace A006154
open scoped BigOperators

def row : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | 1, k => if k = 1 then 1 else 0
  | n+2, k => k*k * row n k + (if 2 ≤ k then row n (k-2) else 0)

theorem support (n k : ℕ) (h : n < k) : row n k = 0 := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero => simp [row, show k ≠ 0 by omega]
  | one => simp [row, show k ≠ 1 by omega]
  | more n ih _ =>
    simp only [row, if_pos (show 2 ≤ k by omega), ih k (by omega),
      ih (k-2) (by omega), Nat.mul_zero, Nat.zero_add]

def seq (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n+1), k.factorial * row n k

variable (m : ℕ)

def state (n : ℕ) : (Fin m → ZMod m) × (Fin m → ZMod m) :=
  (fun k => row n k, fun k => row (n+1) k)

theorem state_step {i j : ℕ} (h : state m i = state m j) :
    state m (i+1) = state m (j+1) := by
  have h₀ := congrArg Prod.fst h
  have h₁ := congrArg Prod.snd h
  have h₀' (k : Fin m) : (row i k : ZMod m) = row j k := congrFun h₀ k
  exact Prod.ext h₁ (funext fun k => by
    change (row (i+2) k : ZMod m) = row (j+2) k
    by_cases hk : 2 ≤ k.val
    · have hx : k.val-2 < m := by have := k.isLt; omega
      simp only [row, if_pos hk, Nat.cast_add, Nat.cast_mul]
      rw [h₀' k, h₀' ⟨k.val-2, hx⟩]
    · simp only [row, if_neg hk, Nat.cast_add, Nat.cast_mul, Nat.cast_zero]
      rw [h₀' k])

theorem state_shift {i j : ℕ} (h : state m i = state m j) (d : ℕ) :
    state m (i+d) = state m (j+d) := by
  induction d with
  | zero => simpa using h
  | succ d ih => exact state_step m ih

theorem seq_cast (n : ℕ) [NeZero m] :
    (seq n : ZMod m) = ∑ k : Fin m, (k.val.factorial : ZMod m) * row n k := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (k.factorial : ZMod m) * row n k)]
  simp only [seq, Nat.cast_sum, Nat.cast_mul]
  let N := max (n+1) m
  calc
    ∑ k ∈ Finset.range (n+1), (k.factorial : ZMod m) * row n k =
        ∑ k ∈ Finset.range N, (k.factorial : ZMod m) * row n k := by
      apply Finset.sum_subset
      · exact Finset.range_mono (le_max_left _ _)
      · intro k _ hn
        rw [Finset.mem_range] at hn
        rw [support n k (by omega)]
        simp
    _ = ∑ k ∈ Finset.range m, (k.factorial : ZMod m) * row n k := by
      symm
      apply Finset.sum_subset
      · exact Finset.range_mono (le_max_right _ _)
      · intro k _ hk
        rw [Finset.mem_range] at hk
        have hz : (k.factorial : ZMod m) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_factorial (NeZero.pos m) (by omega))
        rw [hz, zero_mul]

theorem periodic_recurrence (m : ℕ) (hm : 0 < m) :
    ∃ N P : ℕ, 0 < P ∧ ∀ n : ℕ, N ≤ n → seq (n+P) % m = seq n % m := by
  let : NeZero m := ⟨by omega⟩
  have := Finite.exists_ne_map_eq_of_infinite (state m)
  obtain ⟨i,j,hij,hstate⟩ := this
  have existsOrdered : ∃ i j : ℕ, i < j ∧ state m i = state m j := by
    by_cases h : i < j
    · exact ⟨i,j,h,hstate⟩
    · exact ⟨j,i,by omega,hstate.symm⟩
  obtain ⟨u,v,huv,h⟩ := existsOrdered
  refine ⟨u,v-u,by omega,?_⟩
  intro n hn
  have he := state_shift m h (n-u)
  have e₁ : u+(n-u) = n := by omega
  have e₂ : v+(n-u) = n+(v-u) := by omega
  rw [e₁,e₂] at he
  have hcast : (seq n : ZMod m) = seq (n+(v-u)) := by
    rw [seq_cast m, seq_cast m]
    exact Finset.sum_congr rfl (fun k _ => by
      have h' := congrFun (congrArg Prod.fst he) k
      change (row n k : ZMod m) = row (n+(v-u)) k at h'
      rw [h'])
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast.symm

#print axioms A006154.periodic_recurrence

open PowerSeries

noncomputable section

def s : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n % 2 = 1 then 1 / (n.factorial : ℚ) else 0

def c : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n % 2 = 0 then 1 / (n.factorial : ℚ) else 0

local notation "D" => PowerSeries.derivative ℚ

private theorem dc : D c = s := by
  ext n
  rw [PowerSeries.coeff_derivative]
  simp only [s, c, PowerSeries.coeff_mk, Nat.factorial_succ, Nat.cast_mul]
  by_cases h : n % 2 = 1
  · have h' : (n+1) % 2 = 0 := by omega
    simp only [if_pos h, if_pos h']
    field_simp
    norm_cast
  · have h' : (n+1) % 2 ≠ 0 := by omega
    simp [h, h']

private theorem ds : D s = c := by
  ext n
  rw [PowerSeries.coeff_derivative]
  simp only [s, c, PowerSeries.coeff_mk, Nat.factorial_succ, Nat.cast_mul]
  by_cases h : n % 2 = 0
  · have h' : (n+1) % 2 = 1 := by omega
    simp only [if_pos h, if_pos h']
    field_simp
    norm_cast
  · have h' : (n+1) % 2 ≠ 1 := by omega
    simp [h, h']

private theorem csq : c*c = s*s+1 := by
  apply PowerSeries.derivative.ext
  · simp only [Derivation.leibniz, map_add, PowerSeries.derivative_one, dc, ds, smul_eq_mul,
      add_zero]
    ring
  · simp [s, c, PowerSeries.constantCoeff_mk]

def normalized (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.C (1 / (k.factorial : ℚ)) * s^k

private theorem scale_identity (k : ℕ) : (1 / ((k+1).factorial : ℚ)) * (k+1 : ℕ)
    = 1 / (k.factorial : ℚ) := by
  simp only [Nat.factorial_succ, Nat.cast_mul]
  field_simp

private theorem normalized_s (k : ℕ) :
    normalized k * s = PowerSeries.C ((k+1 : ℕ) : ℚ) * normalized (k+1) := by
  have q : PowerSeries.C ((k+1 : ℕ) : ℚ) * PowerSeries.C (1 / ((k+1).factorial : ℚ))
      = PowerSeries.C (1 / (k.factorial : ℚ)) := by
    rw [← map_mul, mul_comm ((k+1 : ℕ) : ℚ), scale_identity]
  simp only [normalized, pow_succ]
  rw [← mul_assoc (PowerSeries.C _) (PowerSeries.C _) _ , q]
  ring

private theorem d_normalized_succ (k : ℕ) :
    D (normalized (k+1)) = normalized k * c := by
  have q : PowerSeries.C (1 / ((k+1).factorial : ℚ)) *
      PowerSeries.C ((k+1 : ℕ) : ℚ) = PowerSeries.C (1 / (k.factorial : ℚ)) := by
    rw [← map_mul, scale_identity]
  simp only [normalized, Derivation.leibniz, PowerSeries.derivative_C,
    PowerSeries.derivative_pow, ds, smul_eq_mul, mul_zero, add_zero,
    Nat.add_sub_cancel]
  have hc : ((↑(k+1) : PowerSeries ℚ)) = PowerSeries.C ((k+1 : ℕ) : ℚ) := by simp
  rw [hc]
  calc
    _ = (PowerSeries.C (1 / ((k+1).factorial : ℚ)) *
      PowerSeries.C ((k+1 : ℕ) : ℚ)) * s^k*c := by ring
    _ = _ := by rw [q]

private theorem d_two (k : ℕ) :
    D (D (normalized k)) =
      PowerSeries.C ((k*k : ℕ) : ℚ) * normalized k +
      (if 2 ≤ k then normalized (k-2) else 0) := by
  rcases k with _ | _ | k
  · simp [normalized]
  · simp [normalized, ds, dc]
  · simp only [d_normalized_succ, Derivation.leibniz, dc, smul_eq_mul,
      if_pos (show 2 ≤ k+1+1 by omega)]
    have z : k+1+1-2=k := by omega
    have h : c * (normalized k * c) = normalized k * (c*c) := by ring
    rw [z, h, csq, mul_add, mul_one, ← mul_assoc (normalized k) s s, normalized_s k,
      mul_assoc]
    simp only [normalized_s (k+1), Nat.cast_add, Nat.cast_one, Nat.cast_mul,
      map_mul, map_add, map_one]
    ring

def ecoeff (A : PowerSeries ℚ) (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n A

private theorem ecoeff_d (A : PowerSeries ℚ) (n : ℕ) :
    ecoeff (D A) n = ecoeff A (n+1) := by
  simp only [ecoeff, PowerSeries.coeff_derivative, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

private theorem ecoeff_scale (A : PowerSeries ℚ) (r : ℚ) (n : ℕ) :
    ecoeff (PowerSeries.C r*A) n = r * ecoeff A n := by
  simp only [ecoeff, PowerSeries.coeff_C_mul]
  ring

private theorem ecoeff_add (A B : PowerSeries ℚ) (n : ℕ) :
    ecoeff (A+B) n = ecoeff A n + ecoeff B n := by
  simp [ecoeff, mul_add]

private theorem ecoeff_normalized (n k : ℕ) :
    ecoeff (normalized k) n = (row n k : ℚ) := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero =>
    rcases k with _ | k
    · simp [normalized, ecoeff, row]
    · simp [normalized, ecoeff, row, PowerSeries.constantCoeff_mk, s]
  | one =>
    rw [← ecoeff_d]
    rcases k with _ | _ | k
    · simp [normalized, ecoeff, row]
    · simp [normalized, ecoeff, row, ds, c]
    · rw [d_normalized_succ]
      simp [normalized, ecoeff, row, PowerSeries.constantCoeff_mk, s]
  | more n ih _ =>
    rw [← ecoeff_d, ← ecoeff_d, d_two, ecoeff_add, ecoeff_scale, ih]
    by_cases hk : 2 ≤ k
    · simp [row, hk, ih]
    · simp [row, hk, ecoeff]

/-- The exact article sequence: n! times the coefficient of the sum of the first n+1 powers
of the formal odd-block series sinh. Terms of higher block count cannot contribute. -/
def coefficientSeq (n : ℕ) : ℚ := ∑ k ∈ Finset.range (n+1), ecoeff (s^k) n

theorem exact_series (n : ℕ) : coefficientSeq n = (seq n : ℚ) := by
  simp only [coefficientSeq, seq, Nat.cast_sum, Nat.cast_mul]
  apply Finset.sum_congr rfl
  intro k _
  have h := ecoeff_normalized n k
  rw [normalized, ecoeff_scale] at h
  have hn : (k.factorial : ℚ) ≠ 0 := by positivity
  calc
    _ = (k.factorial : ℚ) * ((1/(k.factorial : ℚ))*ecoeff (s^k) n) := by field_simp
    _ = _ := by rw [h]

/-- Complete certification of eventual periodicity of the exact exponential coefficient sequence. -/
theorem eventualPeriodicity (m : ℕ) (hm : 0 < m) :
    ∃ A : ℕ → ℕ, (∀ n, (A n : ℚ) = coefficientSeq n) ∧
    ∃ N P : ℕ, 0 < P ∧ ∀ n : ℕ, N ≤ n → A (n+P) % m = A n % m := by
  exact ⟨seq, fun n => (exact_series n).symm, periodic_recurrence m hm⟩

end

#print axioms A006154.eventualPeriodicity


noncomputable section

def lambda (M : ℕ) : ℕ := Monoid.exponent (ZMod M)ˣ

def threshold (M : ℕ) : ℕ := M.primeFactors.sup M.factorization

private theorem pow_period (M : ℕ) [NeZero M] (x n : ℕ) (hn : threshold M ≤ n) :
    (x : ZMod M) ^ (n+lambda M) = (x : ZMod M)^n := by
  simp only [← Nat.cast_pow]
  suffices h : (M : ℤ) ∣ (x^n : ℕ) - ((x^(n+lambda M) : ℕ) : ℤ) by
    simpa only [Int.cast_natCast] using
      (ZMod.intCast_eq_intCast_iff_dvd_sub (x^(n+lambda M) : ℕ) (x^n : ℕ) M).mpr h
  rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hpe
  apply Int.natCast_dvd.mp
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub (x^(n+lambda M) : ℕ) (x^n : ℕ) (p^e)).mp
  push_cast
  by_cases he : e=0
  · subst e
    let : Subsingleton (ZMod (p^0)) := ZMod.subsingleton_iff.mpr (pow_zero p)
    exact Subsingleton.elim _ _
  by_cases hx : p ∣ x
  · have hm : p ∈ M.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, dvd_trans (dvd_pow_self _ he) hpe, NeZero.ne M⟩
    have h₀ : e ≤ M.factorization p := (hp.pow_dvd_iff_le_factorization (NeZero.ne M)).mp hpe
    have h₁ : M.factorization p ≤ threshold M := Finset.le_sup (f:=M.factorization) hm
    have hde : p^e ∣ x^e := pow_dvd_pow_of_dvd hx e
    have hdn : p^e ∣ x^n := dvd_trans hde (pow_dvd_pow x (by omega))
    have hdn' : p^e ∣ x^(n+lambda M) := dvd_trans hdn (pow_dvd_pow x (by omega))
    rw [← Nat.cast_pow, ← Nat.cast_pow]
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hdn', (ZMod.natCast_eq_zero_iff _ _).mpr hdn]
  · have hc : x.Coprime (p^e) := (hp.coprime_iff_not_dvd.mpr hx).symm.pow_right _
    let a := ZMod.unitOfCoprime x hc
    obtain ⟨b,hb⟩ := (ZMod.unitsMap_surjective hpe) a
    have hpow : a^lambda M = 1 := by
      rw [← hb, ← map_pow, lambda, Monoid.pow_exponent_eq_one, map_one]
    have hpow' : (x : ZMod (p^e))^lambda M = 1 := by
      simpa [a] using congrArg (fun y : (ZMod (p^e))ˣ => (y : ZMod (p^e))) hpow
    rw [pow_add, hpow', mul_one]

private theorem pow_period_int (M : ℕ) [NeZero M] (x : ℤ) (n : ℕ) (hn : threshold M ≤ n) :
    (x : ZMod M) ^ (n+lambda M) = (x : ZMod M)^n := by
  rw [← ZMod.natCast_zmod_val (x : ZMod M)]
  exact pow_period M _ n hn

private def expAt (t : ℤ) : PowerSeries ℚ :=
  PowerSeries.rescale (t : ℚ) (PowerSeries.exp ℚ)

private theorem expAt_mul (a b : ℤ) : expAt a * expAt b = expAt (a+b) := by
  simp only [expAt, Int.cast_add]
  exact PowerSeries.exp_mul_exp_eq_exp_add _ _

private theorem expAt_pow (a : ℤ) (k : ℕ) : expAt a ^ k = expAt (a*k) := by
  induction k with
  | zero => simp [expAt]
  | succ k ih =>
    rw [pow_succ, ih, expAt_mul]
    congr 1
    push_cast
    ring

private theorem two_s : PowerSeries.C (2 : ℚ) * s = - expAt (-1) + expAt 1 := by
  ext n
  simp only [PowerSeries.coeff_C_mul, s, PowerSeries.coeff_mk, map_add, map_neg, expAt,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Int.cast_neg, Int.cast_one,
    Algebra.algebraMap_self, RingHom.id_apply, one_pow]
  by_cases h : n % 2 = 1
  · have ho : Odd n := Nat.odd_iff.mpr h
    rw [if_pos h, ho.neg_one_pow]
    ring
  · have he : Even n := Nat.even_iff.mpr (by omega)
    rw [if_neg h, he.neg_one_pow]
    ring

private theorem ecoeff_expAt (a : ℤ) (n : ℕ) :
    ecoeff (expAt a) n = ((a ^ n : ℤ) : ℚ) := by
  simp only [ecoeff, expAt, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    Algebra.algebraMap_self, RingHom.id_apply, Int.cast_pow]
  field_simp

private theorem ecoeff_sum {α : Type*} (I : Finset α) (f : α → PowerSeries ℚ) (n : ℕ) :
    ecoeff (∑ j ∈ I, f j) n = ∑ j ∈ I, ecoeff (f j) n := by
  simp [ecoeff, Finset.mul_sum]

private theorem ecoeff_expansion (n k : ℕ) :
    ecoeff ((PowerSeries.C (2 : ℚ)*s)^k) n =
    ((∑ j ∈ Finset.range (k+1),
      (k.choose j : ℤ) * (-1)^j * ((k : ℤ)-2*j)^n : ℤ) : ℚ) := by
  rw [two_s, add_pow, ecoeff_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
  have hp : (-expAt (-1))^j * expAt 1^(k-j) =
      PowerSeries.C (((-1 : ℤ)^j : ℤ) : ℚ) * expAt ((k : ℤ)-2*j) := by
    rw [neg_eq_neg_one_mul, mul_pow, expAt_pow, expAt_pow, mul_assoc, expAt_mul]
    push_cast
    have hj' : ((k-j : ℕ) : ℤ) = (k : ℤ)-j := Int.ofNat_sub hjk
    rw [hj']
    have he : (-1 : ℤ) * j + 1 * ((k : ℤ)-j) = (k : ℤ)-2*j := by ring
    rw [he, map_pow, map_neg, map_one]
  rw [hp]
  have heq : (k.choose j : PowerSeries ℚ) = PowerSeries.C (k.choose j : ℚ) := by simp
  rw [heq, mul_comm _ (PowerSeries.C _), ← mul_assoc, ← map_mul, ecoeff_scale,
    ecoeff_expAt]
  push_cast
  ring

private theorem scaled_row (n k : ℕ) :
    ecoeff ((PowerSeries.C (2 : ℚ)*s)^k) n =
      ((2^k * k.factorial * row n k : ℕ) : ℚ) := by
  rw [mul_pow, ← map_pow, ecoeff_scale]
  have h := ecoeff_normalized n k
  rw [normalized, ecoeff_scale] at h
  have hn : (k.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  calc
    _ = (2 : ℚ)^k * (k.factorial : ℚ) *
            ((1/(k.factorial : ℚ))*ecoeff (s^k) n) := by field_simp
    _ = _ := by rw [h]

private theorem binomial_row (n k : ℕ) :
      ((2^k * k.factorial * row n k : ℕ) : ℤ) =
        ∑ j ∈ Finset.range (k+1), (k.choose j : ℤ) * (-1)^j * ((k : ℤ)-2*j)^n := by
  have h := (scaled_row n k).symm.trans (ecoeff_expansion n k)
  exact_mod_cast h

/-- The exact explicit period and preperiod from the manuscript. -/
theorem explicitPeriod (m : ℕ) (hm : 2 ≤ m) :
    let M := m*2^(m-1)
    0 < lambda M ∧
    ∀ n : ℕ, threshold M ≤ n → seq (n+lambda M) % m = seq n % m := by
  let M := m*2^(m-1)
  change 0 < lambda M ∧ ∀ n : ℕ, threshold M ≤ n → seq (n+lambda M) % m = seq n % m
  let : NeZero m := ⟨by omega⟩
  let : NeZero M := ⟨by dsimp [M]; positivity⟩
  refine ⟨Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite, ?_⟩
  intro n hn
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  rw [seq_cast, seq_cast]
  apply Finset.sum_congr rfl
  intro k _
  have hk : k.val ≤ m-1 := by have := k.isLt; omega
  let ell := k.val
  have hpow : (2 : ℕ)^ell * (m*2^(m-1-ell)) = M := by
    calc
      _ = m * 2^(ell+(m-1-ell)) := by rw [pow_add]; ring
      _ = M := by rw [show ell+(m-1-ell) = m-1 by omega]
  have hcast : ((2^ell * ell.factorial * row (n+lambda M) ell : ℕ) : ZMod M) =
      ((2^ell * ell.factorial * row n ell : ℕ) : ZMod M) := by
    have h₁ := congrArg (fun a : ℤ => (a : ZMod M)) (binomial_row (n+lambda M) ell)
    have h₂ := congrArg (fun a : ℤ => (a : ZMod M)) (binomial_row n ell)
    push_cast at h₁ h₂ ⊢
    rw [h₁,h₂]
    apply Finset.sum_congr rfl
    intro j _
    have hh := pow_period_int M ((ell : ℤ)-2*j) n hn
    push_cast at hh
    rw [hh]
  have hc := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  have hd0 : Nat.ModEq (2^ell*(m*2^(m-1-ell)))
      (2^ell*(ell.factorial * row (n+lambda M) ell))
      (2^ell*(ell.factorial * row n ell)) := by
    simpa only [hpow, ← Nat.mul_assoc] using hc
  have hd := Nat.ModEq.mul_left_cancel' (show (2 : ℕ)^ell ≠ 0 by positivity) hd0
  have he := hd.of_mul_right (2^(m-1-ell))
  change (ell.factorial : ZMod m)*row (n+lambda M) ell = (ell.factorial : ZMod m)*row n ell
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr he

end

#print axioms A006154.explicitPeriod

end A006154
