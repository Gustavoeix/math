import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
namespace Tebni

open PowerSeries

abbrev Series := PowerSeries ℚ

/-- Formal differentiation in coefficient coordinates. -/
def D (f : Series) : Series :=
  mk fun i => ((i : ℚ)+1) * coeff ℚ (i+1) f

/-- The normalized formal logarithm on units with constant term one.
Its coefficients integrate f'/f with zero integration constant. -/
def logSeries (f : Seriesˣ) : Series :=
  mk fun j => coeff ℚ (j-1) (D f.val * f.inv) / (j : ℚ)

def geo (a : ℚ) : Series := mk fun i => a^i

theorem geo_inverse (a : ℚ) : geo a * (1 - C ℚ a * X) = 1 := by
  apply PowerSeries.ext
  intro i
  rw [mul_sub,mul_one,← mul_assoc,map_sub]
  cases i with
  | zero => rw [coeff_zero_mul_X,sub_zero,geo,coeff_mk,pow_zero,coeff_zero_one]
  | succ i =>
    rw [coeff_succ_mul_X,coeff_mul_C,geo,coeff_mk,coeff_mk,pow_succ,sub_self,
      coeff_one,if_neg (Nat.succ_ne_zero i)]

def linear (a : ℚ) : Seriesˣ :=
  ⟨1 - C ℚ a * X, geo a, (mul_comm _ _).trans (geo_inverse a), geo_inverse a⟩

/-- The unit (1-X)/(1-2X). -/
def ratio : Seriesˣ := linear 1 * (linear 2)⁻¹

/-- Full array of A355257, including the entries above the diagonal. -/
def A (n r : ℕ) : ℚ :=
  (r.factorial : ℚ) * coeff ℚ r (logSeries ratio * (invOneSubPow ℚ n).val)

/-- The interpolation data in A355259, independent of the formula below. -/
def Interpolates (k : ℕ) (f : Polynomial ℚ) : Prop :=
  f.natDegree ≤ k ∧ ∀ n : ℕ, n ≤ k → f.eval (n : ℚ) = A n (k+1)

def Conjecture : Prop :=
  ∀ k : ℕ, (∃! f, Interpolates k f) ∧
    ∀ f, Interpolates k f → ∀ n : ℕ, f.eval (n : ℚ) = A n (k+1)

end Tebni
