import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

namespace A365794

/-- Weighted walks of n single steps from starting height h to zero,
never crossing below zero. Up-steps have weight one and a down-step
from positive height h has weight alpha h. -/
def dyck (alpha : Nat → Nat) : Nat → Nat → Nat
  | 0, h => if h = 0 then 1 else 0
  | n + 1, 0 => dyck alpha n 1
  | n + 1, h + 1 => dyck alpha n (h + 2) + alpha (h + 1) * dyck alpha n h

/-- Weighted walks of n steps from h to zero, now with horizontal weight
beta h and down-step weight lambda h. -/
def motzkin (beta lambda : Nat → Nat) : Nat → Nat → Nat
  | 0, h => if h = 0 then 1 else 0
  | n + 1, 0 => motzkin beta lambda n 1 + beta 0 * motzkin beta lambda n 0
  | n + 1, h + 1 =>
    motzkin beta lambda n (h + 2) + beta (h + 1) * motzkin beta lambda n (h + 1) +
      lambda (h + 1) * motzkin beta lambda n h

def contractedBeta (alpha : Nat → Nat) : Nat → Nat
  | 0 => alpha 1
  | h + 1 => alpha (2 * (h + 1)) + alpha (2 * (h + 1) + 1)

def contractedLambda (alpha : Nat → Nat) : Nat → Nat
  | 0 => 0
  | h + 1 => alpha (2 * (h + 1)) * alpha (2 * (h + 1) - 1)

/-- Pair the Dyck steps; up/down and down/up merge into a horizontal edge. -/
theorem generic_contraction (alpha : Nat → Nat) (n h : Nat) :
    dyck alpha (2*n) (2*h) =
      motzkin (contractedBeta alpha) (contractedLambda alpha) n h := by
  induction n generalizing h with
  | zero =>
    simp only [dyck, motzkin]
    by_cases hh : h = 0
    · simp [hh]
    · simp [hh, show 2*h ≠ 0 by omega]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega]
    cases h with
    | zero =>
      change dyck alpha (2*n) (2*1) + alpha 1 * dyck alpha (2*n) (2*0) =
        motzkin (contractedBeta alpha) (contractedLambda alpha) n 1 +
          alpha 1 * motzkin (contractedBeta alpha) (contractedLambda alpha) n 0
      rw [ih 1, ih 0]
    | succ h =>
      have h0 : 2*(h+1) = 2*h+1+1 := by omega
      rw [h0]
      simp only [dyck, motzkin, contractedBeta, contractedLambda]
      have h1 : 2 * h + 1 + 2 + 1 = 2 * (h + 2) := by omega
      have h2 : 2 * h + 1 + 1 = 2 * (h + 1) := by omega
      have h3 : 2 * (h + 1) - 1 = 2*h+1 := by omega
      rw [h1, h2, h3]
      rw [ih, ih, ih]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
      ac_rfl

/-- A365794's alternating Stieltjes numerators, indexed by positive height. -/
def stWeight (h : Nat) : Nat :=
  if h % 2 = 0 then 3*h else 4*((h+1)/2)-1

def jBeta (h : Nat) : Nat := 3 + 10*h
def jLambda (h : Nat) : Nat := 6*h*(4*h-1)

private theorem beta_special (h : Nat) :
    contractedBeta stWeight h = jBeta h := by
  cases h with
  | zero => decide
  | succ h =>
    change stWeight (2*(h+1)) + stWeight (2*(h+1)+1) = 3+10*(h+1)
    unfold stWeight
    rw [if_pos (by omega : (2*(h+1))%2 = 0),
        if_neg (by omega : (2*(h+1)+1)%2 ≠ 0)]
    omega

private theorem lambda_special (h : Nat) :
    contractedLambda stWeight h = jLambda h := by
  cases h with
  | zero => decide
  | succ h =>
    change stWeight (2*(h+1)) * stWeight (2*(h+1)-1) = 6*(h+1)*(4*(h+1)-1)
    unfold stWeight
    have h1 : (2 * (h+1)) % 2 = 0 := by omega
    have h2 : (2 * (h+1)-1) % 2 ≠ 0 := by omega
    rw [if_pos h1,if_neg h2]
    have h3 : (2 * (h+1)-1+1)/2 = h+1 := by omega
    rw [h3, ← Nat.mul_assoc 3 2]

/-- Exact coefficientwise equivalence of the proposed Stieltjes
weights and the Jacobi return-path weights, for every n and height.
The separate identification with the OEIS EGF is not asserted here. -/
theorem contraction_A365794 (n h : Nat) :
    dyck stWeight (2*n) (2*h) = motzkin jBeta jLambda n h := by
  rw [generic_contraction]
  congr
  · exact funext beta_special
  · exact funext lambda_special

#print axioms generic_contraction
#print axioms contraction_A365794


/-- Falling factorial over the integers. Negative factors are harmless:
for h>k one of the factors is zero. -/
def falling (k : Nat) : Nat → Int
  | 0 => 1
  | h+1 => ((k : Int) - h) * falling k h

private theorem falling_pascal (k h : Nat) :
    falling (k+1) (h+1) = falling k (h+1) + ((h : Int)+1)*falling k h := by
  induction h with
  | zero => simp [falling]
  | succ h ih =>
      simp only [falling, Int.natCast_succ] at ih ⊢
      rw [show ((k : Int)+1-(h+1)) = (k : Int)-h by ring]
      rw [← mul_assoc, ← mul_assoc]
      have hs := congrArg (fun x : Int => ((k : Int)-h)*x) ih
      linear_combination hs

def W : Nat → Int
  | 0 => 1
  | k+1 => (4*(k : Int)+3)*W k

def kernel (h k : Nat) : Int := 6^h * falling k h * W k

def delta (f : Nat → Int) (k : Nat) : Int := f (k+1) + 2*(k : Int)*f k

private theorem kernel_zero :
    delta (kernel 0) = fun k => kernel 1 k + 3 * kernel 0 k := by
  funext k
  simp [delta, kernel, W, falling]
  ring

private theorem kernel_succ (h : Nat) :
    delta (kernel (h+1)) = fun k =>
      kernel (h+2) k + (3+10*((h : Int)+1))*kernel (h+1) k +
        (6*((h : Int)+1)*(4*((h : Int)+1)-1))*kernel h k := by
  funext k
  unfold delta kernel
  rw [falling_pascal]
  simp only [falling, Int.natCast_succ, W, pow_succ]
  ring

/-- Iterate the exact coefficient derivative in the variable y=e^(2t)-1.
The f(k) are scaled coefficients, using the scale 2^k k!. -/
def deltaIt : Nat → (Nat → Int) → Nat → Int
  | 0, f, k => f k
  | n+1, f, k => delta (deltaIt n f) k

private theorem deltaIt_comm (n : Nat) (f : Nat → Int) :
    deltaIt n (delta f) = deltaIt (n+1) f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [deltaIt, ih]

private theorem deltaIt_add (n : Nat) (f g : Nat → Int) :
    deltaIt n (fun k => f k + g k) = fun k => deltaIt n f k + deltaIt n g k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [deltaIt, ih]
    funext k
    simp only [delta]
    ring

private theorem deltaIt_smul (n : Nat) (c : Int) (f : Nat → Int) :
    deltaIt n (fun k => c * f k) = fun k => c * deltaIt n f k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [deltaIt, ih]
    funext k
    simp only [delta]
    ring

private theorem kernel_at_zero (h : Nat) : kernel h 0 = if h=0 then 1 else 0 := by
  cases h with
  | zero => decide
  | succ h =>
    have hz : ∀ h, falling 0 (h+1) = 0 := by
      intro j
      induction j with
      | zero => decide
      | succ j ih =>
        change ((0 : Int) - (j+1 : Nat)) * falling 0 (j+1) = 0
        rw [ih, Int.mul_zero]
    simp [kernel, hz]

/-- The weighted Motzkin recurrence gives these derivatives of the
explicit falling-factorial kernel, for every height. -/
theorem moments_of_kernel (n h : Nat) :
    deltaIt n (kernel h) 0 = (motzkin jBeta jLambda n h : Int) := by
  induction n generalizing h with
  | zero =>
    simp only [deltaIt, motzkin, kernel_at_zero]
    split <;> rfl
  | succ n ih =>
    rw [← deltaIt_comm]
    cases h with
    | zero =>
      rw [kernel_zero, deltaIt_add, deltaIt_smul]
      simp only [ih, motzkin, jBeta, Nat.mul_zero, Nat.add_zero, Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int]
    | succ h =>
      rw [kernel_succ, deltaIt_add, deltaIt_add, deltaIt_smul, deltaIt_smul]
      have hs : ((4*(h+1)-1 : Nat) : Int) = 4*((h : Int)+1)-1 := by omega
      simp only [ih, motzkin, jBeta, jLambda, Int.natCast_add, Int.natCast_mul, Int.natCast_succ]
      rw [hs]
      ring

open scoped BigOperators

/-- Stirling numbers of the second kind, by the usual recurrence. -/
def S2 : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 0
  | n+1, k+1 => (k+1) * S2 n (k+1) + S2 n k

private theorem S2_zero_of_lt : ∀ n k : Nat, n < k → S2 n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
        change (k+1)*S2 n (k+1) + S2 n k = 0
        rw [ih (k+1) (by omega), ih k (by omega)]
        simp

/-- Coefficient of Newton order k in the n-th derivative at zero,
for the scaled Newton powers used by delta. -/
def wt (n k : Nat) : Int := 2^(n-k)*(S2 n k : Int)

private theorem wt_zero (n : Nat) : wt (n+1) 0 = 0 := by simp [wt,S2]

private theorem wt_above (n k : Nat) (h : n < k) : wt n k = 0 := by
  simp [wt, S2_zero_of_lt n k h]

private theorem wt_recur (n k : Nat) :
    wt (n+1) (k+1) = wt n k + 2*((k : Int)+1)*wt n (k+1) := by
  unfold wt
  simp only [S2, Int.natCast_add, Int.natCast_mul, Int.natCast_succ, Nat.add_sub_add_right]
  by_cases hk : k < n
  · have he : n-k = n-(k+1)+1 := by omega
    rw [he, pow_succ]
    ring
  · rw [S2_zero_of_lt n (k+1) (by omega)]
    simp

private theorem shift_weighted_tail (n : Nat) (f : Nat → Int) :
    (∑ k ∈ Finset.range (n+1), (2*((k : Int)+1)*wt n (k+1))*f (k+1)) =
      ∑ k ∈ Finset.range (n+1), (2*(k : Int)*wt n k)*f k := by
  let g : Nat → Int := fun k => (2*(k : Int)*wt n k)*f k
  change (∑ k ∈ Finset.range (n+1), g (k+1)) = ∑ k ∈ Finset.range (n+1), g k
  have hu := Finset.sum_range_succ' g (n+1)
  have hv := Finset.sum_range_succ g (n+1)
  have hz : g 0 = 0 := by simp [g]
  have hn : g (n+1) = 0 := by simp [g, wt_above n (n+1) (by omega)]
  rw [hz, add_zero] at hu
  rw [hn, add_zero] at hv
  exact hu.symm.trans hv

/-- Exact Stirling transform of the iterated coefficient derivative. -/
theorem deltaIt_stirling (n : Nat) (f : Nat → Int) :
    deltaIt n f 0 = ∑ k ∈ Finset.range (n+1), wt n k * f k := by
  induction n generalizing f with
  | zero => simp [deltaIt, wt, S2]
  | succ n ih =>
    rw [← deltaIt_comm, ih]
    have hs := Finset.sum_range_succ' (fun k => wt (n+1) k * f k) (n+1)
    rw [hs, wt_zero, zero_mul, add_zero]
    have hleft :
        (∑ k ∈ Finset.range (n+1), wt n k * delta f k) =
          ∑ k ∈ Finset.range (n+1),
            (wt n k * f (k+1) + (2*(k : Int)*wt n k)*f k) := by
      apply Finset.sum_congr rfl
      intro k _
      unfold delta
      ring
    have hright :
        (∑ k ∈ Finset.range (n+1), wt (n+1) (k+1) * f (k+1)) =
          ∑ k ∈ Finset.range (n+1),
            (wt n k * f (k+1) + (2*((k : Int)+1)*wt n (k+1))*f (k+1)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [wt_recur, add_mul]
    rw [hleft, hright, Finset.sum_add_distrib, Finset.sum_add_distrib, shift_weighted_tail]

/-- Exact A365794 coefficient formula, as recorded in the OEIS:
sum over k from zero to n of 2^(n-k) S(n,k) product_{j<k}(4j+3). -/
def oeisCoeff (n : Nat) : Int := ∑ k ∈ Finset.range (n+1), wt n k * W k

/-- A365794's nth term equals the coefficient assigned by its
Stieltjes continued fraction, using the weighted Dyck interpretation. -/
theorem stieltjes_A365794 (n : Nat) :
    (dyck stWeight (2*n) 0 : Int) = oeisCoeff n := by
  have hc := congrArg (fun z : Nat => (z : Int)) (contraction_A365794 n 0)
  rw [Nat.mul_zero] at hc
  rw [hc, ← moments_of_kernel, deltaIt_stirling]
  apply Finset.sum_congr rfl
  intro k _
  simp [kernel, falling]

#print axioms stieltjes_A365794


/-- Count first hits of height zero; a positive-length first hit is
impossible when the walk starts at zero. -/
def hit (alpha : Nat → Nat) : Nat → Nat → Nat
  | 0, h => if h=0 then 1 else 0
  | _+1, 0 => 0
  | n+1, h+1 => hit alpha n (h+2) + alpha (h+1) * hit alpha n h

/-- Coefficient of the product of two formal series at degree n. -/
def cv (f g : Nat → Nat) : Nat → Nat
  | 0 => f 0 * g 0
  | n+1 => f 0 * g (n+1) + cv (fun k => f (k+1)) g n

private theorem cv_add (f g e : Nat → Nat) (n : Nat) :
    cv (fun k => f k + g k) e n = cv f e n + cv g e n := by
  induction n generalizing f g with
  | zero => simp [cv, Nat.add_mul]
  | succ n ih =>
      simp only [cv, ih, Nat.add_mul]
      ac_rfl

private theorem cv_mul (f g : Nat → Nat) (c n : Nat) :
    cv (fun k => c * f k) g n = c * cv f g n := by
  induction n generalizing f with
  | zero => simp [cv, Nat.mul_assoc]
  | succ n ih =>
      simp [cv, ih, Nat.mul_assoc, Nat.mul_add]

private theorem cv_zero (g : Nat → Nat) (n : Nat) :
    cv (fun _ => 0) g n = 0 := by
  induction n with
  | zero => simp [cv]
  | succ n ih => simp [cv, ih]

private def tailA (alpha : Nat → Nat) (h : Nat) : Nat := alpha (h+1)

private theorem hit_shift (alpha : Nat → Nat) (n h : Nat) :
    hit alpha (n+1) (h+1) = alpha 1 * dyck (tailA alpha) n h := by
  induction n generalizing h with
  | zero =>
    cases h with
    | zero => simp [hit, dyck]
    | succ h => simp [hit, dyck]
  | succ n ih =>
    cases h with
    | zero =>
        change hit alpha (n+1) 2 + alpha 1 * 0 = alpha 1 * dyck (tailA alpha) n 1
        rw [ih 1, Nat.mul_zero, Nat.add_zero]
    | succ h =>
        change hit alpha (n+1) (h+3) + alpha (h+2) * hit alpha (n+1) (h+1) =
          alpha 1 * (dyck (tailA alpha) n (h+2) + tailA alpha (h+1)*dyck (tailA alpha) n h)
        rw [ih (h+2), ih h]
        unfold tailA
        ring

private theorem firstReturn (alpha : Nat → Nat) (n h : Nat) :
    dyck alpha n h = cv (fun k => hit alpha k h) (fun k => dyck alpha k 0) n := by
  induction n generalizing h with
  | zero => simp [dyck, hit, cv]
  | succ n ih =>
    cases h with
    | zero =>
        change dyck alpha (n+1) 0 =
          hit alpha 0 0 * dyck alpha (n+1) 0 +
            cv (fun k => hit alpha (k+1) 0) (fun k => dyck alpha k 0) n
        change dyck alpha (n+1) 0 = 1 * dyck alpha (n+1) 0 +
          cv (fun _ => 0) (fun k => dyck alpha k 0) n
        simp only [cv_zero, Nat.one_mul, Nat.add_zero]
    | succ h =>
        change dyck alpha n (h+2) + alpha (h+1)*dyck alpha n h =
          0 * dyck alpha (n+1) 0 +
            cv (fun k => hit alpha k (h+2) + alpha (h+1)*hit alpha k h)
              (fun k => dyck alpha k 0) n
        rw [Nat.zero_mul, Nat.zero_add, cv_add, cv_mul, ← ih (h+2), ← ih h]

/-- Coefficientwise form of
D_alpha(t)=1/(1-alpha(1)*t^2*D_tail(t)).
Together with D(0)=1, D'(0)=0 this is the Stieltjes fraction recursion;
substitution x=t² gives the ordinary series of the return coefficients. -/
theorem stieltjes_reciprocal_coeff (alpha : Nat → Nat) (n : Nat) :
    dyck alpha (n+2) 0 = alpha 1 *
      cv (fun k => dyck (tailA alpha) k 0) (fun k => dyck alpha k 0) n := by
  change dyck alpha (n+1) 1 = _
  rw [firstReturn alpha (n+1) 1]
  change 0 * dyck alpha (n+1) 0 +
      cv (fun k => hit alpha (k+1) 1) (fun k => dyck alpha k 0) n = _
  have hh : (fun k => hit alpha (k+1) 1) =
      fun k => alpha 1 * dyck (tailA alpha) k 0 := by
    funext k
    exact hit_shift alpha k 0
  rw [hh, cv_mul, Nat.zero_mul, Nat.zero_add]

#print axioms stieltjes_reciprocal_coeff

private theorem cv_finset (f g : Nat → Nat) (n : Nat) :
    cv f g n = ∑ k ∈ Finset.range (n+1), f k * g (n-k) := by
  induction n generalizing f with
  | zero => simp [cv]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [cv, Nat.sub_zero]
    rw [add_comm, ih]
    simp_rw [Nat.add_sub_add_right]

/-- Full return-path generating function in t; the Stieltjes variable is
x=t² since only even lengths return from zero to zero. -/
def returnSeries (alpha : Nat → Nat) : PowerSeries Nat :=
  PowerSeries.mk (fun n => dyck alpha n 0)

private theorem series_prod (alpha : Nat → Nat) (n : Nat) :
    PowerSeries.coeff n (returnSeries (tailA alpha) * returnSeries alpha) =
      cv (fun k => dyck (tailA alpha) k 0) (fun k => dyck alpha k 0) n := by
  rw [PowerSeries.coeff_mul, cv_finset]
  simp only [returnSeries, PowerSeries.coeff_mk]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => dyck (tailA alpha) i 0 * dyck alpha j 0) n

/-- Exact formal generating-function equation for the S fraction:
D(t) = 1 + alpha(1) * t² * D_tail(t) * D(t).
This equation is the reciprocal form after moving the nonconstant term
to the left in a coefficient ring. -/
theorem stieltjes_series_equation (alpha : Nat → Nat) :
    returnSeries alpha = 1 + PowerSeries.X^2 *
      (PowerSeries.C (alpha 1) * (returnSeries (tailA alpha) * returnSeries alpha)) := by
  apply PowerSeries.ext
  intro n
  rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow_mul']
  rw [show PowerSeries.coeff n (returnSeries alpha) = dyck alpha n 0 by
    simp [returnSeries]]
  cases n with
  | zero => simp [dyck]
  | succ n =>
    cases n with
    | zero => simp [dyck]
    | succ n =>
        rw [if_neg (by omega), if_pos (by omega), zero_add, PowerSeries.coeff_C_mul]
        rw [show n+1+1-2 = n by omega, series_prod]
        exact stieltjes_reciprocal_coeff alpha n

private theorem parity_zero (alpha : Nat → Nat) (n h : Nat) (hne : n%2 ≠ h%2) :
    dyck alpha n h = 0 := by
  induction n generalizing h with
  | zero =>
    simp only [dyck]
    rw [if_neg (by omega)]
  | succ n ih =>
    cases h with
    | zero =>
        change dyck alpha n 1 = 0
        apply ih
        omega
    | succ h =>
      change dyck alpha n (h+2) + alpha (h+1)*dyck alpha n h = 0
      rw [ih (h+2) (by omega), ih h (by omega), Nat.mul_zero]

/-- Substitution x=t² in the OEIS ordinary GF gives the return series
for the proposed Stieltjes fraction, coefficientwise. -/
theorem A365794_even_and_odd (n : Nat) :
    ((PowerSeries.coeff (2*n) (returnSeries stWeight) : Nat) : Int) = oeisCoeff n
     ∧ PowerSeries.coeff (2*n+1) (returnSeries stWeight) = 0 := by
  simp only [returnSeries, PowerSeries.coeff_mk]
  exact ⟨stieltjes_A365794 n, parity_zero stWeight (2*n+1) 0 (by omega)⟩

#print axioms stieltjes_series_equation
#print axioms A365794_even_and_odd

private theorem cv_even (f g : Nat → Nat) (n : Nat) (hf : ∀ k, f (2*k+1)=0) :
    cv f g (2*n) = cv (fun k => f (2*k)) (fun k => g (2*k)) n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega]
    change f 0 * g (2*n+1+1) +
        (f 1 * g (2*n+1) + cv (fun k => f (k+1+1)) g (2*n)) =
      f (2*0) * g (2*(n+1)) +
        cv (fun k => f (2*(k+1))) (fun k => g (2*k)) n
    have h1 : f 1 = 0 := hf 0
    have ht : ∀ k, f (2*k+1+1+1) = 0 := by
      intro k
      rw [show 2*k+1+1+1 = 2*(k+1)+1 by omega]
      exact hf (k+1)
    rw [h1, Nat.zero_mul, Nat.zero_add, ih (fun k => f (k+1+1)) ht]
    rw [show 2*n+1+1 = 2*(n+1) by omega]
    congr 1

/-- Ordinary series in the Stieltjes variable x (one power per pair). -/
def ordinaryReturn (alpha : Nat → Nat) : PowerSeries Nat :=
  PowerSeries.mk (fun n => dyck alpha (2*n) 0)

/-- Formal ordinary Stieltjes equation, equivalent to
F_alpha=1/(1-alpha(1)*x*F_tail), with constant term 1. -/
theorem ordinary_stieltjes_equation (alpha : Nat → Nat) :
    ordinaryReturn alpha = 1 + PowerSeries.X *
      (PowerSeries.C (alpha 1) * (ordinaryReturn (tailA alpha) * ordinaryReturn alpha)) := by
  apply PowerSeries.ext
  intro n
  rw [map_add, PowerSeries.coeff_one]
  rw [show PowerSeries.coeff n (ordinaryReturn alpha) = dyck alpha (2*n) 0 by
      simp [ordinaryReturn]]
  rw [← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul']
  cases n with
  | zero => simp [dyck]
  | succ n =>
    rw [if_neg (by omega), if_pos (by omega), zero_add, PowerSeries.coeff_C_mul]
    rw [show n+1-1=n by omega]
    rw [show 2*(n+1)=2*n+2 by omega, stieltjes_reciprocal_coeff]
    rw [cv_even _ _ n (fun k => parity_zero (tailA alpha) (2*k+1) 0 (by omega))]
    congr 1
    rw [PowerSeries.coeff_mul, cv_finset]
    simp only [ordinaryReturn, PowerSeries.coeff_mk]
    exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => dyck (tailA alpha) (2*i) 0 * dyck alpha (2*j) 0) n).symm

theorem A365794_ordinary_coeff (n : Nat) :
    ((PowerSeries.coeff n (ordinaryReturn stWeight) : Nat) : Int) = oeisCoeff n := by
  simpa [ordinaryReturn] using stieltjes_A365794 n

#print axioms ordinary_stieltjes_equation
#print axioms A365794_ordinary_coeff

end A365794
