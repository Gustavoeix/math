import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped BigOperators
namespace A119537Bases

/-- Count choices of fives and twos; the number of ones is forced. -/
def countParts (m : Nat) : Nat :=
  ∑ w ∈ Finset.range (m/5+1), ((m-5*w)/2+1)

/-- Fill the rows with the first n^2 denumerants of A000115. -/
def seqMatrix (n : Nat) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => countParts (n * i.val + j.val)


/-- Solutions of u+2v+5w=m. The Fin bounds do not exclude any
nonnegative solution because the equation bounds every coordinate. -/
abbrev Solutions (m : Nat) :=
  {t : Fin (m+1) × Fin (m+1) × Fin (m+1) //
    t.1.val + 2*t.2.1.val + 5*t.2.2.val = m}

private abbrev Choices (m : Nat) := Σ w : Fin (m/5+1), Fin ((m-5*w.val)/2+1)

private def encode (m : Nat) (c : Choices m) : Solutions m := by
  rcases c with ⟨w,v⟩
  have hw := w.isLt
  have hv := v.isLt
  exact ⟨(⟨m-2*v.val-5*w.val, by omega⟩,⟨v.val, by omega⟩,⟨w.val, by omega⟩), by
    change m-2*v.val-5*w.val+2*v.val+5*w.val=m
    omega⟩

private def decode (m : Nat) (c : Solutions m) : Choices m := by
  rcases c with ⟨⟨u,v,w⟩, hc⟩
  change u.val+2*v.val+5*w.val=m at hc
  exact ⟨⟨w.val, by omega⟩, ⟨v.val, by
    change v.val < (m-5*w.val)/2+1
    omega⟩⟩

private def choicesEquiv (m : Nat) : Choices m ≃ Solutions m where
  toFun := encode m
  invFun := decode m
  left_inv := by
    intro c
    rcases c with ⟨w,v⟩
    rfl
  right_inv := by
    intro c
    rcases c with ⟨⟨u,v,w⟩, hc⟩
    change u.val+2*v.val+5*w.val=m at hc
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      change m-2*v.val-5*w.val=u.val
      omega
    · rfl

/-- The exact matrix entry is the cardinality of the actual solution set. -/
theorem countParts_card_solutions (m : Nat) : Fintype.card (Solutions m) = countParts m := by
  classical
  rw [← Fintype.card_congr (choicesEquiv m)]
  unfold Choices countParts
  simp only [Fintype.card_sigma, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun w => (m-5*w)/2+1) (m/5+1)

#print axioms countParts_card_solutions


/-- Unbounded nonnegative solutions, without an auxiliary coordinate bound. -/
def RawSolutions (m : Nat) :=
  {t : Nat × Nat × Nat // t.1 + 2*t.2.1 + 5*t.2.2 = m}

private def rawEquiv (m : Nat) : Solutions m ≃ RawSolutions m where
  toFun c := ⟨(c.val.1.val,c.val.2.1.val,c.val.2.2.val),c.property⟩
  invFun c := by
    rcases c with ⟨⟨u,v,w⟩, h⟩
    change u+2*v+5*w=m at h
    exact ⟨(⟨u,by omega⟩,⟨v,by omega⟩,⟨w,by omega⟩),h⟩
  left_inv := by rintro ⟨⟨u,v,w⟩, h⟩; rfl
  right_inv := by rintro ⟨⟨u,v,w⟩, h⟩; rfl

theorem denumerant_card (m : Nat) : Nat.card (RawSolutions m) = countParts m := by
  rw [← Nat.card_congr (rawEquiv m), Nat.card_eq_fintype_card, countParts_card_solutions]

#print axioms denumerant_card

private theorem certify {n : Nat}
    {A L U : Matrix (Fin n) (Fin n) ℤ} {D v : Int}
    (hEq : L * A = U)
    (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular)
    (hdL : (∏ i, L i i) = D)
    (hdU : (∏ i, U i i) = D * v) (hD : D ≠ 0) :
    A.det = v := by
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M.det) hEq
  rw [Matrix.det_mul, Matrix.det_of_isLowerTriangular _ hL,
      Matrix.det_of_isUpperTriangular hU, hdL, hdU] at h
  exact mul_left_cancel₀ hD h

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def L1 : Matrix (Fin 1) (Fin 1) ℤ :=
    !![1]
private def U1 : Matrix (Fin 1) (Fin 1) ℤ :=
    !![1]

/-- Exact determinant at order 1. -/
theorem det1 : (seqMatrix 1).det = 1 := by
  apply certify (L := L1) (U := U1) (D := 1)
  · have h : ∀ ij : Fin 1 × Fin 1,
        (L1 * seqMatrix 1) ij.1 ij.2 = U1 ij.1 ij.2 := by decide
    ext i j
    exact h (i,j)
  · decide
  · decide
  · decide
  · decide
  · decide

private def L2 : Matrix (Fin 2) (Fin 2) ℤ :=
    !![1, 0;
    (-2), 1]
private def U2 : Matrix (Fin 2) (Fin 2) ℤ :=
    !![1, 1;
    0, 0]

/-- Exact determinant at order 2. -/
theorem det2 : (seqMatrix 2).det = 0 := by
  apply certify (L := L2) (U := U2) (D := 1)
  · have h : ∀ ij : Fin 2 × Fin 2,
        (L2 * seqMatrix 2) ij.1 ij.2 = U2 ij.1 ij.2 := by decide
    ext i j
    exact h (i,j)
  · decide
  · decide
  · decide
  · decide
  · decide

private def L3 : Matrix (Fin 3) (Fin 3) ℤ :=
    !![1, 0, 0;
    (-2), 1, 0;
    (-3), (-1), 1]
private def U3 : Matrix (Fin 3) (Fin 3) ℤ :=
    !![1, 1, 2;
    0, 1, 0;
    0, 0, (-3)]

/-- Exact determinant at order 3. -/
theorem det3 : (seqMatrix 3).det = (-3) := by
  apply certify (L := L3) (U := U3) (D := 1)
  · have h : ∀ ij : Fin 3 × Fin 3,
        (L3 * seqMatrix 3) ij.1 ij.2 = U3 ij.1 ij.2 := by decide
    ext i j
    exact h (i,j)
  · decide
  · decide
  · decide
  · decide
  · decide

private def L4 : Matrix (Fin 4) (Fin 4) ℤ :=
    !![1, 0, 0, 0;
    (-3), 1, 0, 0;
    (-4), (-1), 1, 0;
    2, 2, (-3), 1]
private def U4 : Matrix (Fin 4) (Fin 4) ℤ :=
    !![1, 1, 2, 2;
    0, 1, (-1), 0;
    0, 0, (-3), (-3);
    0, 0, 0, 1]

/-- Exact determinant at order 4. -/
theorem det4 : (seqMatrix 4).det = (-3) := by
  apply certify (L := L4) (U := U4) (D := 1)
  · have h : ∀ ij : Fin 4 × Fin 4,
        (L4 * seqMatrix 4) ij.1 ij.2 = U4 ij.1 ij.2 := by decide
    ext i j
    exact h (i,j)
  · decide
  · decide
  · decide
  · decide
  · decide

private def L5 : Matrix (Fin 5) (Fin 5) ℤ :=
    !![1, 0, 0, 0, 0;
    (-4), 1, 0, 0, 0;
    (-6), (-1), 1, 0, 0;
    2, 0, (-2), 1, 0;
    3, 2, (-4), 0, 1]
private def U5 : Matrix (Fin 5) (Fin 5) ℤ :=
    !![1, 1, 2, 2, 3;
    0, 1, (-2), (-1), (-4);
    0, 0, (-5), (-5), (-10);
    0, 0, 0, 0, 0;
    0, 0, 0, 0, 0]

/-- Exact determinant at order 5. -/
theorem det5 : (seqMatrix 5).det = 0 := by
  apply certify (L := L5) (U := U5) (D := 1)
  · have h : ∀ ij : Fin 5 × Fin 5,
        (L5 * seqMatrix 5) ij.1 ij.2 = U5 ij.1 ij.2 := by decide
    ext i j
    exact h (i,j)
  · decide
  · decide
  · decide
  · decide
  · decide

private def L6 : Matrix (Fin 6) (Fin 6) ℤ :=
    !![1, 0, 0, 0, 0, 0;
    (-5), 1, 0, 0, 0, 0;
    (-8), (-1), 1, 0, 0, 0;
    6, (-1), (-13), 7, 0, 0;
    24, 9, 0, (-24), 13, 0;
    (-7), 0, 0, 6, (-5), 1]
private def U6 : Matrix (Fin 6) (Fin 6) ℤ :=
    !![1, 1, 2, 2, 3, 4;
    0, 1, (-3), (-2), (-5), (-9);
    0, 0, (-7), (-6), (-14), (-21);
    0, 0, 0, (-13), (-14), (-21);
    0, 0, 0, 0, 9, 33;
    0, 0, 0, 0, 0, (-6)]

/-- Exact determinant at order 6. -/
theorem det6 : (seqMatrix 6).det = (-54) := by
  apply certify (L := L6) (U := U6) (D := 91)
  · have h : ∀ ij : Fin 6 × Fin 6,
        (L6 * seqMatrix 6) ij.1 ij.2 = U6 ij.1 ij.2 := by decide
    ext i j
    exact h (i,j)
  · decide
  · decide
  · decide
  · decide
  · decide

private def L7 : Matrix (Fin 7) (Fin 7) ℤ :=
    !![1, 0, 0, 0, 0, 0, 0;
    (-6), 1, 0, 0, 0, 0, 0;
    (-4), (-2), 1, 0, 0, 0, 0;
    2, 8, (-7), 2, 0, 0, 0;
    (-34), 0, 27, (-26), 8, 0, 0;
    22, 0, 7, 0, (-22), 13, 0;
    14, (-20), 49, 0, (-34), (-14), 20]
private def U7 : Matrix (Fin 7) (Fin 7) ℤ :=
    !![1, 1, 2, 2, 3, 4, 5;
    0, 1, (-4), (-2), (-7), (-11), (-16);
    0, 0, (-4), (-6), (-10), (-16), (-19);
    0, 0, 0, 8, 10, 20, 15;
    0, 0, 0, 0, (-26), (-60), (-59);
    0, 0, 0, 0, 0, 35, 42;
    0, 0, 0, 0, 0, 0, 49]

/-- Exact determinant at order 7. -/
theorem det7 : (seqMatrix 7).det = 343 := by
  apply certify (L := L7) (U := U7) (D := 4160)
  · have h : ∀ ij : Fin 7 × Fin 7,
        (L7 * seqMatrix 7) ij.1 ij.2 = U7 ij.1 ij.2 := by decide
    ext i j
    exact h (i,j)
  · decide
  · decide
  · decide
  · decide
  · decide

/-- Complete finite prefix before the vanishing theorem for n ≥ 8. -/
theorem first_seven_determinants :
    (seqMatrix 1).det = 1 ∧ (seqMatrix 2).det = 0 ∧
    (seqMatrix 3).det = -3 ∧ (seqMatrix 4).det = -3 ∧
    (seqMatrix 5).det = 0 ∧ (seqMatrix 6).det = -54 ∧
    (seqMatrix 7).det = 343 :=
  ⟨det1, det2, det3, det4, det5, det6, det7⟩

#print axioms first_seven_determinants
end A119537Bases
