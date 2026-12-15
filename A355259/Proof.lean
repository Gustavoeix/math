import Spec

noncomputable section
namespace Tebni

open Finset
section SeriesProof
open PowerSeries

theorem normalized_log (f : Seriesˣ) :
    coeff ℚ 0 (logSeries f) = 0 ∧ D (logSeries f) * f.val = D f.val := by
  constructor
  · simp only [logSeries,coeff_mk,Nat.cast_zero,div_zero]
  · have h : D (logSeries f) = D f.val * f.inv := by
      apply PowerSeries.ext
      intro i
      rw [D,coeff_mk,logSeries,coeff_mk,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
      exact mul_div_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero i : (i:ℚ)+1 ≠ 0)
    rw [h,mul_assoc,f.inv_val,mul_one]

theorem log_unique (f : Seriesˣ) (L : Series) (z : coeff ℚ 0 L = 0)
    (h : D L * f.val = D f.val) : L = logSeries f := by
  have eq : D L = D (logSeries f) := by
    have e := congrArg (fun x : Series => x * f.inv) (h.trans (normalized_log f).2.symm)
    simpa only [mul_assoc,f.val_inv,mul_one] using e
  apply PowerSeries.ext
  intro j
  cases j with
  | zero => exact z.trans (normalized_log f).1.symm
  | succ i =>
    have e := congrArg (coeff ℚ i) eq
    simp only [D,coeff_mk] at e
    exact mul_left_cancel₀ (by exact_mod_cast Nat.succ_ne_zero i : (i:ℚ)+1 ≠ 0) e

theorem ratio_formula : ratio.val = (1-X)*geo 2 ∧ ratio.inv = (1-C ℚ 2*X)*geo 1 := by
  change (1-C ℚ 1*X)*geo 2 = _ ∧ (1-C ℚ 2*X)*geo 1 = _
  rw [map_one,one_mul]
  exact ⟨rfl,rfl⟩

theorem fraction : ratio.val * (1 - C ℚ 2 * X) = 1 - X ∧ coeff ℚ 0 ratio.val = 1 := by
  rw [ratio_formula.1,mul_assoc,geo_inverse,mul_one,sub_mul,one_mul,map_sub,
    coeff_zero_X_mul,sub_zero,geo,coeff_mk,pow_zero]
  exact ⟨rfl,rfl⟩

theorem ratio_coeff (i : ℕ) : coeff ℚ (i+1) ratio.val = 2^i := by
  rw [ratio_formula.1,sub_mul,one_mul,map_sub,coeff_succ_X_mul,geo,
    coeff_mk,coeff_mk,pow_succ]
  ring

private theorem diff_ratio : D ratio.val * (1-C ℚ 2*X) = geo 2 := by
  apply PowerSeries.ext
  intro i
  rw [mul_sub,mul_one,← mul_assoc,map_sub]
  cases i with
  | zero =>
    rw [coeff_zero_mul_X,sub_zero,D,coeff_mk,ratio_coeff,geo,coeff_mk]
    simp
  | succ i =>
    rw [coeff_succ_mul_X,coeff_mul_C,D,coeff_mk,coeff_mk,ratio_coeff,ratio_coeff,
      geo,coeff_mk,pow_succ,Nat.cast_add,Nat.cast_one]
    ring

theorem logarithmic_derivative : D ratio.val * ratio.inv = geo 2 * geo 1 := by
  rw [ratio_formula.2,← mul_assoc,diff_ratio]

private theorem geometric (m : ℕ) : (∑ i ∈ range m, (2:ℚ)^i) = 2^m-1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih,pow_succ]; ring

theorem log_coeff (j : ℕ) : coeff ℚ j (logSeries ratio) = ((2:ℚ)^j-1)/j := by
  cases j with
  | zero => rw [(normalized_log ratio).1]; simp
  | succ i =>
    rw [logSeries,coeff_mk,Nat.add_sub_cancel,logarithmic_derivative,coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [geo,coeff_mk,one_pow,mul_one,geometric]

theorem log_expansion : logSeries ratio =
    mk (fun j => ((2:ℚ)^j-1)/j) := by
  apply PowerSeries.ext
  intro j
  rw [coeff_mk,log_coeff]

theorem inverse_power (n : ℕ) : (invOneSubPow ℚ n).val * (1-X)^n = 1 := by
  rw [← invOneSubPow_inv_eq_one_sub_pow]
  exact (invOneSubPow ℚ n).val_inv

theorem binomial_coeff (n d : ℕ) :
    coeff ℚ d (invOneSubPow ℚ n).val = (n.ascFactorial d : ℚ)/d.factorial := by
  cases n with
  | zero =>
    rw [invOneSubPow_zero,Units.val_one,coeff_one]
    cases d with
    | zero => simp
    | succ d => simp [Nat.zero_ascFactorial]
  | succ n =>
    rw [invOneSubPow_val_succ_eq_mk_add_choose,coeff_mk,
      Nat.ascFactorial_eq_factorial_mul_choose, Nat.choose_symm_add (a := n), Nat.cast_mul]
    apply (eq_div_iff (by exact_mod_cast d.factorial_ne_zero : (d.factorial:ℚ) ≠ 0)).mpr
    exact mul_comm _ _

/-- The summation index i is j-1 in the manuscript. -/
def weight (r i : ℕ) : ℕ := i.factorial * r.choose (i+1) * (2^(i+1)-1)

private theorem clear_factorials {r i : ℕ} (h : i < r) :
    (r.factorial:ℚ) * (((2:ℚ)^(i+1)-1)/(↑(i+1:ℕ):ℚ)) =
    (weight r i:ℚ) * (r-(i+1)).factorial := by
  have h2 : 1 ≤ (2:ℕ)^(i+1) := Nat.one_le_pow _ _ (by decide)
  have fact := Nat.choose_mul_factorial_mul_factorial (show i+1 ≤ r from h)
  rw [← fact, Nat.factorial_succ, weight, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h2, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one]
  have hn : (↑(i+1:ℕ):ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  field_simp
  ring

theorem convolution (n r : ℕ) :
    A n r = ∑ i ∈ range r, (weight r i:ℚ) * n.ascFactorial (r-(i+1)) := by
  rw [A,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ',
    (normalized_log ratio).1,zero_mul,add_zero,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [log_coeff,binomial_coeff,← mul_assoc,clear_factorials (mem_range.mp hi),mul_assoc]
  have nz : (↑(r-(i+1)).factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [mul_div_cancel₀ _ nz]

end SeriesProof

open Polynomial

def PNat (k : ℕ) : Polynomial ℕ :=
  ∑ i ∈ range (k+1), C (weight (k+1) i) * ascPochhammer ℕ (k-i)

def P (k : ℕ) : Polynomial ℚ := (PNat k).map (Nat.castRingHom ℚ)

theorem formula (k : ℕ) : P k =
    ∑ i ∈ range (k+1), C (weight (k+1) i : ℚ) * ascPochhammer ℚ (k-i) := by
  simp [P,PNat,Polynomial.map_sum]

theorem integer_coeff (k d : ℕ) : (P k).coeff d = ((PNat k).coeff d : ℚ) := by
  rw [P,coeff_map]; rfl

theorem evaluation (k n : ℕ) : (P k).eval (n : ℚ) = A n (k+1) := by
  rw [formula,eval_finset_sum,convolution]
  simp only [eval_mul,eval_C,ascPochhammer_nat_eq_natCast_ascFactorial,Nat.add_sub_add_right]

theorem degree_bound (k : ℕ) : (P k).natDegree ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro d hd
  rw [formula,finset_sum_coeff]
  apply sum_eq_zero
  intro i _
  rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by rw [ascPochhammer_natDegree]; omega :
    (ascPochhammer ℚ (k-i)).natDegree < d),mul_zero]

theorem top_coeff (k : ℕ) : (P k).coeff k = (k : ℚ)+1 := by
  rw [formula,finset_sum_coeff,sum_eq_single 0]
  · have mon := (monic_ascPochhammer ℚ k).coeff_natDegree
    rw [ascPochhammer_natDegree] at mon
    rw [coeff_C_mul,Nat.sub_zero,mon,mul_one]
    simp [weight]
  · intro i hi nz
    have le := mem_range.mp hi
    rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by rw [ascPochhammer_natDegree]; omega :
      (ascPochhammer ℚ (k-i)).natDegree < k),mul_zero]
  · simp

theorem degree_leading (k : ℕ) :
    (P k).degree = (k : WithBot ℕ) ∧ (P k).leadingCoeff = (k : ℚ)+1 := by
  have nz : (P k).coeff k ≠ 0 := by
    rw [top_coeff]
    exact_mod_cast Nat.succ_ne_zero k
  have deg := natDegree_eq_of_le_of_coeff_ne_zero (degree_bound k) nz
  have ne : P k ≠ 0 := fun h => nz (by rw [h,coeff_zero])
  rw [degree_eq_natDegree ne,← coeff_natDegree,deg,top_coeff]
  exact ⟨rfl,rfl⟩

theorem nodes (k : ℕ) : Interpolates k (P k) :=
  ⟨degree_bound k,fun n _ => evaluation k n⟩

theorem uniqueness {k : ℕ} {f g : Polynomial ℚ}
    (hf : Interpolates k f) (hg : Interpolates k g) : f = g := by
  by_contra h
  let Z := (range (k+1)).image (fun i : ℕ => (i : ℚ))
  have size : Z.card = k+1 := by
    unfold Z
    rw [card_image_of_injective _ (Nat.cast_injective (R := ℚ)),card_range]
  have sub : Z.val ⊆ (f-g).roots := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp (show x ∈ Z from hx)
    have le := Nat.le_of_lt_succ (mem_range.mp hn)
    rw [mem_roots (sub_ne_zero.mpr h), IsRoot, eval_sub,hf.2 n le,hg.2 n le,sub_self]
  have b := (card_le_degree_of_subset_roots sub).trans
    ((natDegree_sub_le f g).trans (max_le hf.1 hg.1))
  omega

theorem interpolation (k : ℕ) : ∃! f, Interpolates k f :=
  ⟨P k,nodes k,fun _ h => uniqueness h (nodes k)⟩

/-- The OEIS polynomial is chosen solely from its interpolation property. -/
def p (k : ℕ) : Polynomial ℚ := Classical.choose (interpolation k).exists

theorem p_spec (k : ℕ) : Interpolates k (p k) :=
  Classical.choose_spec (interpolation k).exists

theorem identification (k : ℕ) : p k = P k := uniqueness (p_spec k) (nodes k)

theorem column (k n : ℕ) : (p k).eval (n : ℚ) = A n (k+1) := by
  rw [identification,evaluation]

theorem coefficients (k d : ℕ) : ∃ m : ℕ, (p k).coeff d = (m : ℚ) := by
  rw [identification]
  exact ⟨_,integer_coeff k d⟩

theorem shape (k : ℕ) : (p k).degree = (k : WithBot ℕ) ∧
    (p k).leadingCoeff = (k : ℚ)+1 := by rw [identification]; exact degree_leading k

theorem zero_column : p 0 = 1 := by
  rw [identification,formula]
  simp [show weight 1 0 = 1 by decide]

theorem zero_node (k : ℕ) : A 0 (k+1) = (k.factorial : ℚ)*(2^(k+1)-1) := by
  rw [A,PowerSeries.invOneSubPow_zero,Units.val_one,mul_one,log_coeff,Nat.factorial_succ,Nat.cast_mul]
  have h : (↑(k+1:ℕ):ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [mul_comm _ (k.factorial:ℚ),mul_assoc,mul_div_cancel₀ _ h]

theorem tebni : Conjecture := by
  intro k
  refine ⟨interpolation k,?_⟩
  intro f hf n
  rw [uniqueness hf (p_spec k),column]

end Tebni
#print axioms Tebni.geo_inverse
#print axioms Tebni.normalized_log
#print axioms Tebni.log_unique
#print axioms Tebni.ratio_formula
#print axioms Tebni.fraction
#print axioms Tebni.ratio_coeff
#print axioms Tebni.logarithmic_derivative
#print axioms Tebni.log_coeff
#print axioms Tebni.log_expansion
#print axioms Tebni.inverse_power
#print axioms Tebni.binomial_coeff
#print axioms Tebni.convolution
#print axioms Tebni.formula
#print axioms Tebni.integer_coeff
#print axioms Tebni.evaluation
#print axioms Tebni.degree_bound
#print axioms Tebni.top_coeff
#print axioms Tebni.degree_leading
#print axioms Tebni.nodes
#print axioms Tebni.uniqueness
#print axioms Tebni.interpolation
#print axioms Tebni.p_spec
#print axioms Tebni.identification
#print axioms Tebni.column
#print axioms Tebni.coefficients
#print axioms Tebni.shape
#print axioms Tebni.zero_column
#print axioms Tebni.zero_node
#print axioms Tebni.tebni
