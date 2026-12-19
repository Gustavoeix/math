import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

namespace A028362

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

#print axioms stieltjes_series_equation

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

open scoped BigOperators

def stWeight (B h : Nat) : Nat :=
  if h%2=0 then B*2^(h/2-1)*(2^(h/2)-1)
  else 2^(h/2)*(1+B*2^(h/2))

def jBeta (B : Nat) : Nat → Nat
  | 0 => 1+B
  | h+1 => B*2^h*(2^(h+1)-1) + 2^(h+1)*(1+B*2^(h+1))

def jLambda (B : Nat) : Nat → Nat
  | 0 => 0
  | h+1 => B*2^h*(2^(h+1)-1) * (2^h*(1+B*2^h))

private theorem beta_special (B h : Nat) : contractedBeta (stWeight B) h = jBeta B h := by
  cases h with
  | zero => simp [contractedBeta, stWeight, jBeta]
  | succ h =>
    simp only [contractedBeta, stWeight, jBeta]
    rw [if_pos (by omega : (2*(h+1))%2=0),
      if_neg (by omega : (2*(h+1)+1)%2≠0)]
    have ha : (2*(h+1))/2=h+1 := by omega
    have hb : (2*(h+1)+1)/2=h+1 := by omega
    rw [ha,hb,Nat.add_sub_cancel]

private theorem lambda_special (B h : Nat) : contractedLambda (stWeight B) h = jLambda B h := by
  cases h with
  | zero => rfl
  | succ h =>
    simp only [contractedLambda, stWeight, jLambda]
    rw [if_pos (by omega : (2*(h+1))%2=0),
      if_neg (by omega : (2*(h+1)-1)%2≠0)]
    have ha : (2*(h+1))/2=h+1 := by omega
    have hb : (2*(h+1)-1)/2=h := by omega
    rw [ha,hb,Nat.add_sub_cancel]

theorem contraction_A028362 (B n h : Nat) :
    dyck (stWeight B) (2*n) (2*h) = motzkin (jBeta B) (jLambda B) n h := by
  rw [generic_contraction]
  congr
  · exact funext (beta_special B)
  · exact funext (lambda_special B)

def qFall (x : Int) : Nat → Int
  | 0 => 1
  | h+1 => (x-2^h)*qFall x h

private theorem qFall_double (x : Int) (h : Nat) :
    qFall (2*x) (h+1) = 2^h*(2*x-1)*qFall x h := by
  induction h with
  | zero => simp [qFall]
  | succ h ih =>
    change (2*x-2^(h+1))*qFall (2*x) (h+1) =
      2^(h+1)*(2*x-1)*((x-2^h)*qFall x h)
    rw [ih, pow_succ]
    ring

def scale (B : Nat) : Nat → Int
  | 0 => 1
  | h+1 => (B : Int)*2^h*scale B h

def kernel (B h k : Nat) : Int := scale B h * qFall (2^k) h

def T (B : Nat) (f : Nat → Int) (k : Nat) : Int := (1+(B : Int)*2^k)*f (k+1)

private theorem kernel_at_zero (B h : Nat) :
    kernel B h 0 = if h=0 then 1 else 0 := by
  have hzero : ∀ h, qFall 1 (h+1) = 0 := by
    intro h
    induction h with
    | zero => simp [qFall]
    | succ h ih =>
      change (1-(2 : Int)^(h+1))*qFall 1 (h+1)=0
      rw [ih,mul_zero]
  cases h with
  | zero => simp [kernel,scale,qFall]
  | succ h => simp [kernel,hzero]

private theorem kernel_zero (B : Nat) :
    T B (kernel B 0) = fun k => kernel B 1 k + (jBeta B 0 : Int)*kernel B 0 k := by
  funext k
  simp [T,kernel,qFall,scale,jBeta]
  ring

private theorem kernel_succ (B h : Nat) :
    T B (kernel B (h+1)) = fun k =>
      kernel B (h+2) k + (jBeta B (h+1) : Int)*kernel B (h+1) k +
        (jLambda B (h+1) : Int)*kernel B h k := by
  funext k
  unfold T kernel
  rw [show (2 : Int)^(k+1)=2*2^k by rw [pow_succ'], qFall_double]
  have hn : 1 ≤ (2 : Nat)^(h+1) := Nat.one_le_of_lt (Nat.pow_pos (by decide))
  simp only [jBeta,jLambda, Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
    Int.cast_ofNat_Int, Int.natCast_sub hn]
  simp only [qFall, scale]
  simp only [pow_succ]
  ring

def Tit (B : Nat) : Nat → (Nat → Int) → Nat → Int
  | 0,f,k => f k
  | n+1,f,k => T B (Tit B n f) k

private theorem Tit_comm (B n : Nat) (f : Nat → Int) : Tit B n (T B f) = Tit B (n+1) f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Tit,ih]

private theorem Tit_add (B n : Nat) (f g : Nat → Int) :
    Tit B n (fun k => f k+g k) = fun k => Tit B n f k+Tit B n g k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Tit,ih]
    funext k
    simp only [T]
    ring

private theorem Tit_smul (B n : Nat) (c : Int) (f : Nat → Int) :
    Tit B n (fun k => c*f k) = fun k => c*Tit B n f k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Tit,ih]
    funext k
    simp only [T]
    ring

theorem moments_kernel (B n h : Nat) :
    Tit B n (kernel B h) 0 = (motzkin (jBeta B) (jLambda B) n h : Int) := by
  induction n generalizing h with
  | zero =>
    simp only [Tit, motzkin, kernel_at_zero]
    split <;> rfl
  | succ n ih =>
    rw [← Tit_comm]
    cases h with
    | zero =>
      rw [kernel_zero, Tit_add,Tit_smul]
      simp only [ih, motzkin,Int.natCast_add,Int.natCast_mul]
    | succ h =>
      rw [kernel_succ,Tit_add,Tit_add,Tit_smul,Tit_smul]
      simp only [ih,motzkin,Int.natCast_add,Int.natCast_mul]

private theorem Tit_const (B n k : Nat) :
    Tit B n (fun _ => 1) k = ∏ i ∈ Finset.range n, (1+(B : Int)*2^(k+i)) := by
  induction n generalizing k with
  | zero => simp [Tit]
  | succ n ih =>
    rw [Tit,T,ih,Finset.prod_range_succ']
    simp only [Nat.add_zero]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [show k+1+i=k+(i+1) by omega]

def prodMoment (B n : Nat) : Nat := ∏ i ∈ Finset.range n, (1+B*2^i)

theorem ordinary_moment (B n : Nat) :
    PowerSeries.coeff n (ordinaryReturn (stWeight B)) = prodMoment B n := by
  simp only [ordinaryReturn,PowerSeries.coeff_mk]
  have he := contraction_A028362 B n 0
  simp only [Nat.mul_zero] at he
  rw [he]
  apply Int.ofNat_inj.mp
  rw [← moments_kernel, show kernel B 0 = (fun _ => 1) by funext k; simp [kernel,qFall,scale]]
  rw [Tit_const]
  simp [prodMoment, Nat.cast_prod]

def oeis (n : Nat) : Nat := ∏ i ∈ Finset.range (n-1), (1+2^(i+1))

theorem shifted_certified (n : Nat) : PowerSeries.coeff n (ordinaryReturn (stWeight 2)) = oeis (n+1) := by
  rw [ordinary_moment]
  simp only [oeis, prodMoment, Nat.add_sub_cancel]
  apply Finset.prod_congr rfl
  intro i _
  rw [pow_succ']

/-- Exact index correction, with the current zeroth coefficient retained. -/
theorem current_series_eq :
    PowerSeries.mk oeis = 1 + PowerSeries.X * ordinaryReturn (stWeight 2) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mk,map_add,PowerSeries.coeff_one,← pow_one PowerSeries.X,
    PowerSeries.coeff_X_pow_mul']
  cases n with
  | zero => simp [oeis]
  | succ n =>
    rw [if_neg (by omega),if_pos (by omega),zero_add,show n+1-1=n by omega]
    exact (shifted_certified n).symm

#print axioms ordinary_stieltjes_equation
#print axioms shifted_certified
#print axioms current_series_eq


noncomputable section

private def Rprod (n : Nat) : Rat :=
  ∏ i ∈ Finset.range n, ((2 : Rat)^(i+1)+1)/((2 : Rat)^(i+1)-1)

def R : Nat → Rat
  | 0 => 1
  | n+1 => 1+Rprod n

private theorem twoPow_gt (n : Nat) : (1 : Rat) < 2^(n+1) :=
  one_lt_pow₀ (by norm_num) (by omega)

private theorem Rpos (h : Nat) : 0 < R h := by
  cases h with
  | zero => norm_num [R]
  | succ h =>
    unfold R Rprod
    have hp : 0 < ∏ i ∈ Finset.range h, ((2 : Rat)^(i+1)+1)/((2 : Rat)^(i+1)-1) :=
      Finset.prod_pos (fun i _ => div_pos (by positivity) (sub_pos.mpr (twoPow_gt i)))
    linarith

private def A1 (h : Nat) : Rat := 2^h*(1+2^h)
private def B1 (h : Nat) : Rat := 2^h*(2^(h+1)-1)

private theorem balanceR (h : Nat) :
    B1 h*(R (h+2)-R (h+1)) = A1 h*(R (h+1)-R h) := by
  cases h with
  | zero => norm_num [R,Rprod,A1,B1,Finset.prod_range_succ]
  | succ h =>
    have h1 : (2 : Rat)^(h+1)-1 ≠ 0 := ne_of_gt (sub_pos.mpr (twoPow_gt h))
    have h2 : (2 : Rat)^(h+1+1)-1 ≠ 0 := ne_of_gt (sub_pos.mpr (twoPow_gt (h+1)))
    simp only [R,A1,B1,Rprod]
    rw [Finset.prod_range_succ, Finset.prod_range_succ (n:=h)]
    field_simp
    ring

private def F (h : Nat) : PowerSeries Rat :=
  PowerSeries.map (Nat.castRingHom Rat) (ordinaryReturn (fun i => stWeight 1 (h+i)))

private theorem F_eq (h : Nat) :
    F h = 1 + PowerSeries.X * (PowerSeries.C (stWeight 1 (h+1) : Rat) * (F (h+1)*F h)) := by
  have ht : tailA (fun i => stWeight 1 (h+i)) = fun i => stWeight 1 (h+1+i) := by
    funext i
    have he : h+(i+1)=h+1+i := by omega
    simp only [tailA,he]
  have hs := congrArg (PowerSeries.map (Nat.castRingHom Rat))
    (ordinary_stieltjes_equation (fun i => stWeight 1 (h+i)))
  rw [ht] at hs
  have hcast : (Nat.castRingHom Rat) (stWeight 1 (h+1)) = (stWeight 1 (h+1) : Rat) := rfl
  simpa only [F,map_add,map_one,map_mul,PowerSeries.map_X,PowerSeries.map_C,hcast] using hs

private theorem Fconst (h : Nat) : PowerSeries.constantCoeff (F h) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [F,PowerSeries.coeff_map,ordinaryReturn,dyck]

private theorem A1eq (h : Nat) : (stWeight 1 (2*h+1) : Rat) = A1 h := by
  unfold stWeight A1
  rw [if_neg (by omega : (2*h+1)%2≠0),show (2*h+1)/2=h by omega]
  push_cast
  simp

private theorem B1eq (h : Nat) : (stWeight 1 (2*h+1+1) : Rat) = B1 h := by
  unfold stWeight B1
  rw [if_pos (by omega : (2*h+1+1)%2=0),show (2*h+1+1)/2=h+1 by omega,
    Nat.add_sub_cancel,Nat.one_mul]
  have hn : 1 ≤ (2 : Nat)^(h+1) := Nat.one_le_of_lt (Nat.pow_pos (by decide))
  push_cast [Nat.cast_sub hn]
  rfl

private def U (h : Nat) : Rat := R h / R (h+1)
private def V (h : Nat) : Rat := 1-U h

private theorem U_ne (h : Nat) : U h ≠ 0 := by unfold U; exact div_ne_zero (Rpos _).ne' (Rpos _).ne'

def patchedOdd (h : Nat) : Rat := A1 h*U h
def patchedEven (h : Nat) : Rat := B1 h*R (h+2)/R (h+1)

private theorem mix_coeff (h : Nat) : patchedEven h = B1 h+A1 h*V h := by
  unfold patchedEven V U
  have e := balanceR h
  have hn := (Rpos (h+1)).ne'
  field_simp
  linear_combination e

private theorem mix_u (h : Nat) : patchedEven h*U (h+1)=B1 h := by
  unfold patchedEven U
  have h1 := (Rpos (h+1)).ne'
  have h2 := (Rpos (h+2)).ne'
  field_simp

local notation "C" => PowerSeries.C
local notation "X" => (PowerSeries.X : PowerSeries Rat)

private def G (h : Nat) : PowerSeries Rat := C (U h)*F (2*h) + C (V h)
private def Q (h : Nat) : PowerSeries Rat := 1-X*(C (patchedEven h)*G (h+1))
private def H (h : Nat) : PowerSeries Rat := (Q h)⁻¹

private theorem Qconst (h : Nat) : PowerSeries.constantCoeff (Q h)=1 := by simp [Q]
private theorem Gconst (h : Nat) : PowerSeries.constantCoeff (G h)=1 := by simp [G,V,Fconst]
private theorem Hconst (h : Nat) : PowerSeries.constantCoeff (H h)=1 := by
  simp [H,PowerSeries.constantCoeff_inv,Qconst]

private theorem QH (h : Nat) : Q h*H h=1 :=
  PowerSeries.mul_inv_cancel _ (by rw [Qconst]; exact one_ne_zero)

private theorem mix_ps (h : Nat) :
    C (patchedEven h)*G (h+1) = C (B1 h)*F (2*h+1+1)+C (A1 h*V h) := by
  have he₁ := congrArg (fun z : Rat => (C z : PowerSeries Rat)) (mix_u h)
  have e₂ : patchedEven h*V (h+1)=A1 h*V h := by
    unfold V at ⊢
    have h₁ := mix_u h
    have h₂ := mix_coeff h
    unfold V at h₂
    linear_combination h₂-h₁
  have he₂ := congrArg (fun z : Rat => (C z : PowerSeries Rat)) e₂
  simp only [map_mul] at he₁ he₂
  unfold G
  rw [show 2*(h+1)=2*h+1+1 by omega, mul_add, ← mul_assoc, he₁, he₂, map_mul]

private theorem even_rec (h : Nat) :
    G h = 1 + X*C (patchedOdd h)*H h*G h := by
  have h₀ := F_eq (2*h)
  have h₁ := F_eq (2*h+1)
  rw [A1eq] at h₀
  rw [B1eq] at h₁
  have hu : C (U h)+C (V h)=(1 : PowerSeries Rat) := by rw [← map_add]; simp [V]
  have hc : C (A1 h*V h) = C (A1 h)*C (V h) := by rw [map_mul]
  have ho : C (patchedOdd h) = C (A1 h)*C (U h) := by simp [patchedOdd,map_mul]
  have q : Q h = 1-X*(C (B1 h)*F (2*h+1+1)+C (A1 h*V h)) := by rw [Q,mix_ps]
  have hqf : Q h*F (2*h+1)=1-X*C (A1 h*V h)*F (2*h+1) := by
    rw [q]
    linear_combination h₁
  have hge : (1-X*C (A1 h*V h)*F (2*h+1))*F (2*h)=G h := by
    unfold G
    rw [hc]
    linear_combination (C (V h))*h₀ - F (2*h)*hu
  have hd : G h-1=X*C (patchedOdd h)*F (2*h+1)*F (2*h) := by
    unfold G
    rw [ho]
    linear_combination (C (U h))*h₀+hu
  have he : Q h*(G h-1)=X*C (patchedOdd h)*G h := by
    rw [hd]
    calc
      _ = X*C (patchedOdd h)*(Q h*F (2*h+1))*F (2*h) := by ring
      _ = _ := by rw [hqf,mul_assoc (X*C (patchedOdd h)),hge]
  have hj : H h*Q h=1 := by rw [mul_comm,QH]
  linear_combination H h * he - (G h-1)*hj

private theorem odd_rec (h : Nat) :
    H h = 1+X*C (patchedEven h)*G (h+1)*H h := by
  have hh := QH h
  unfold Q at hh
  linear_combination hh

private theorem G_zero :
    G 0 = PowerSeries.map (Nat.castRingHom Rat) (PowerSeries.mk oeis) := by
  apply PowerSeries.ext
  intro n
  have hU : U 0=1/2 := by norm_num [U,R,Rprod]
  have hV : V 0=1/2 := by norm_num [V,hU]
  have hF : (PowerSeries.coeff n (F 0)) = (prodMoment 1 n : Rat) := by
    simp [F,PowerSeries.coeff_map,ordinary_moment]
  have hx : ∀ n, prodMoment 1 (n+1) = 2 * oeis (n+1) := by
    intro n
    rw [prodMoment,Finset.prod_range_succ']
    simp only [oeis,Nat.add_sub_cancel,Nat.one_mul,pow_zero]
    ring
  rw [G,hU,hV,map_add,PowerSeries.coeff_C_mul,PowerSeries.coeff_C,PowerSeries.coeff_map]
  simp only [PowerSeries.coeff_mk]
  rw [show 2*0=0 by decide,hF]
  cases n with
  | zero => norm_num [prodMoment,oeis]
  | succ n =>
    simp only [if_neg (Nat.succ_ne_zero n)]
    rw [hx]
    push_cast
    ring

/-- The corrected S-fraction for the current (unshifted) OEIS indexing.
Even and odd tails are presented as an alternating first-return system. -/
theorem corrected_current :
    ∃ E O : Nat → PowerSeries Rat,
      E 0 = PowerSeries.map (Nat.castRingHom Rat) (PowerSeries.mk oeis) ∧
      ∀ h, PowerSeries.constantCoeff (E h)=1 ∧ PowerSeries.constantCoeff (O h)=1 ∧
        E h=1+X*C (patchedOdd h)*O h*E h ∧
        O h=1+X*C (patchedEven h)*E (h+1)*O h := by
  exact ⟨G,H,G_zero,fun h => ⟨Gconst h,Hconst h,even_rec h,odd_rec h⟩⟩

#print axioms corrected_current
end


theorem stated_shift_weights (h : Nat) :
    stWeight 2 (2*h+1) = 2^h*(1+2^(h+1)) ∧
    stWeight 2 (2*h+2) = 2^(h+1)*(2^(h+1)-1) := by
  constructor
  · unfold stWeight
    rw [if_neg (by omega),show (2*h+1)/2=h by omega,pow_succ' 2 h]
  · unfold stWeight
    rw [if_pos (by omega),show (2*h+2)/2=h+1 by omega,Nat.add_sub_cancel,
      pow_succ' 2 h]

theorem stated_corrected_weights (h : Nat) :
    patchedOdd h = 2^h*(1+2^h)*R h/R (h+1) ∧
    patchedEven h = 2^h*(2^(h+1)-1)*R (h+2)/R (h+1) := by
  constructor
  · simp [patchedOdd,A1,U,mul_div_assoc]
  · rfl

private theorem coeff_cons_agrees (w : Rat) (n : Nat)
    (f g f' g' : PowerSeries Rat)
    (hf : ∀ j ≤ n, PowerSeries.coeff j f = PowerSeries.coeff j f')
    (hg : ∀ j ≤ n, PowerSeries.coeff j g = PowerSeries.coeff j g') :
    PowerSeries.coeff (n+1) (1+PowerSeries.X*(PowerSeries.C w*(f*g))) =
      PowerSeries.coeff (n+1) (1+PowerSeries.X*(PowerSeries.C w*(f'*g'))) := by
  simp only [map_add, PowerSeries.coeff_one, Nat.succ_ne_zero, if_false, zero_add]
  rw [← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  simp only [if_pos (show 1 ≤ n+1 by omega),Nat.add_sub_cancel,PowerSeries.coeff_C_mul]
  congr 1
  simp only [PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have he : ij.1+ij.2=n := Finset.mem_antidiagonal.mp hij
  rw [hf ij.1 (by omega),hg ij.2 (by omega)]

/-- Constant-one alternating first-return equations uniquely determine
the formal Stieltjes series, coefficient by coefficient. -/
theorem alternating_unique (a b : Nat → Rat) (E O E' O' : Nat → PowerSeries Rat)
    (he : ∀ h, PowerSeries.constantCoeff (E h)=1)
    (ho : ∀ h, PowerSeries.constantCoeff (O h)=1)
    (he' : ∀ h, PowerSeries.constantCoeff (E' h)=1)
    (ho' : ∀ h, PowerSeries.constantCoeff (O' h)=1)
    (se : ∀ h, E h = 1 + PowerSeries.X*(PowerSeries.C (a h)*(O h*E h)))
    (so : ∀ h, O h = 1 + PowerSeries.X*(PowerSeries.C (b h)*(E (h+1)*O h)))
    (se' : ∀ h, E' h = 1 + PowerSeries.X*(PowerSeries.C (a h)*(O' h*E' h)))
    (so' : ∀ h, O' h = 1 + PowerSeries.X*(PowerSeries.C (b h)*(E' (h+1)*O' h))) :
    E=E' ∧ O=O' := by
  have H : ∀ n h, PowerSeries.coeff n (E h)=PowerSeries.coeff n (E' h) ∧
      PowerSeries.coeff n (O h)=PowerSeries.coeff n (O' h) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro h
      cases n with
      | zero =>
        simp only [PowerSeries.coeff_zero_eq_constantCoeff,he,ho,he',ho',and_self]
      | succ n =>
        constructor
        · rw [se h,se' h]
          exact coeff_cons_agrees _ _ _ _ _ _ (fun j hj => (ih j (by omega) h).2)
            (fun j hj => (ih j (by omega) h).1)
        · rw [so h,so' h]
          exact coeff_cons_agrees _ _ _ _ _ _ (fun j hj => (ih j (by omega) (h+1)).1)
            (fun j hj => (ih j (by omega) h).2)
  exact ⟨funext fun h => PowerSeries.ext (fun n => (H n h).1),
         funext fun h => PowerSeries.ext (fun n => (H n h).2)⟩

#print axioms stated_shift_weights
#print axioms stated_corrected_weights
#print axioms alternating_unique

end A028362
