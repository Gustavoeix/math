import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs

namespace A119537
def denumerant (m : Nat) := (m ^ 2 + 8 * m + 26) / 20
def residuePart : Nat → Nat
  | 0 => 6
  | 1 => 10
  | 2 => 6
  | _ => 14
private theorem polyShift (m : Nat) :
    (m+10)^2 + 8 * (m+10) + 26 = m^2 + 8*m+26 + 20*(m+9) := by
  simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul]
  omega
private theorem modStable (m : Nat) :
    (m ^ 2 + 8*m+26) % 20 = residuePart (m % 5) + 5 * (m % 2) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
      by_cases h : m < 10
      · have hm : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 ∨ m=9 := by omega
        rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      · have mshift : m = m - 10 + 10 := by omega
        have hs := ih (m-10) (by omega)
        have hp := polyShift (m-10)
        have hm : m^2 + 8*m+26 = (m-10)^2 + 8*(m-10)+26 + 20*((m-10)+9) := by
           rw [← mshift] at hp
           exact hp
        rw [hm]
        have hmod (x y : Nat) : (x + 20*y) % 20 = x%20 := by
          rw [Nat.add_mod]
          simp
        rw [hmod, hs]
        have h5 : (m-10)%5=m%5 := by omega
        have h2 : (m-10)%2=m%2 := by omega
        rw [h5,h2]

theorem decomposition (m : Nat) :
    20 * denumerant m + residuePart (m % 5) + 5 * (m % 2)
    = m ^ 2 + 8*m+26 := by
  unfold denumerant
  rw [Nat.add_assoc, ← modStable]
  omega


open scoped BigOperators

private def bp (j r : Nat) : ℚ := residuePart ((r + j) % 5)
private def ep (j r : Nat) : ℚ := ((r+j)%2 : Nat)

private def a8 (n : Nat) : Matrix (Fin n) (Fin 8) ℚ := fun i k =>
  let t := n * i.val
  match k.val with
  | 0 => 1
  | 1 => t
  | 2 => (t : ℚ)^2
  | 7 => if t%2 = 1 then 1 else 0
  | l => if t%5 = l-2 then 1 else 0

private def b8 (n : Nat) : Matrix (Fin 8) (Fin n) ℚ := fun k j =>
  match k.val with
  | 0 => (j.val : ℚ)^2 + 8*j.val + 26 - bp j.val 0 - 5*ep j.val 0
  | 1 => 2*(j.val : ℚ)+8
  | 2 => 1
  | 7 => 5*(ep j.val 0-ep j.val 1)
  | l => bp j.val 0-bp j.val (l-2)

private theorem mod5Pieces (t j : Nat) :
    bp j 0 - (residuePart ((t+j)%5) : ℚ) =
    (if t%5=1 then bp j 0-bp j 1 else 0) +
    (if t%5=2 then bp j 0-bp j 2 else 0) +
    (if t%5=3 then bp j 0-bp j 3 else 0) +
    (if t%5=4 then bp j 0-bp j 4 else 0) := by
  have hw : t%5=0 ∨ t%5=1 ∨ t%5=2 ∨ t%5=3 ∨ t%5=4 := by omega
  have hs : (t+j)%5 = (t%5+j)%5 := by rw [Nat.add_mod t j, Nat.add_mod (t%5) j]; simp
  rw [hs]
  rcases hw with hh|hh|hh|hh|hh <;> simp [hh, bp]

private theorem mod2Pieces (t j : Nat) :
    5*ep j 0 - 5*((t+j)%2 : Nat) =
    if t%2=1 then 5*(ep j 0-ep j 1) else 0 := by
  have hw : t%2=0 ∨ t%2=1 := by omega
  have hs : (t+j)%2 = (t%2+j)%2 := by rw [Nat.add_mod t j, Nat.add_mod (t%2) j]; simp
  rw [hs]
  rcases hw with hh|hh <;> simp [hh, ep]
  ring

def denMatrix (n : Nat) : Matrix (Fin n) (Fin n) ℚ := fun i j => denumerant (n*i.val+j.val)
private theorem factor (n : Nat) : (20 : ℚ) • denMatrix n = a8 n * b8 n := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, denMatrix, Matrix.mul_apply]
  have hD := congrArg (fun v : Nat => (v : ℚ)) (decomposition (n*i.val+j.val))
  push_cast at hD
  have h5 := mod5Pieces (n*i.val) j.val
  have h2 := mod2Pieces (n*i.val) j.val
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, a8, b8, Fin.val_zero, Fin.val_succ, Nat.reduceAdd, Nat.reduceSub]
  simp only [one_mul, mul_one, ite_mul, zero_mul, add_zero]
  push_cast
  ring_nf at hD h5 h2 ⊢
  linarith only [hD, h5, h2]

private theorem factorEven (n : Nat) (hn : n%2 = 0) :
    ∃ A : Matrix (Fin n) (Fin 7) ℚ, ∃ B : Matrix (Fin 7) (Fin n) ℚ,
      (20 : ℚ) • denMatrix n = A * B := by
  refine ⟨fun i k => a8 n i k.castSucc, fun k j => b8 n k.castSucc j, ?_⟩
  rw [factor]
  ext i j
  change (∑ k : Fin 8, a8 n i k * b8 n k j) =
    ∑ k : Fin 7, a8 n i k.castSucc * b8 n k.castSucc j
  rw [Fin.sum_univ_castSucc]
  have hm : (n*i.val)%2 = 0 := by simp [Nat.mul_mod n i.val 2, hn]
  simp [a8, hm]

theorem every_det_zero_from_eight (n : Nat) (hn : 8 ≤ n) :
    (denMatrix n).det = 0 := by
  have hR : ((20 : ℚ) • denMatrix n).rank < n := by
    by_cases h8 : n = 8
    · subst n
      obtain ⟨A,B,hAB⟩ := factorEven 8 (by decide)
      rw [hAB]
      have hx := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_width A)
      omega
    · rw [factor]
      have hx := (Matrix.rank_mul_le_left (a8 n) (b8 n)).trans (Matrix.rank_le_width (a8 n))
      omega
  have hz : ((20 : ℚ) • denMatrix n).det = 0 := by
    by_contra h
    have he := Matrix.rank_of_det_ne_zero h
    simp only [Fintype.card_fin] at he
    omega
  rw [Matrix.det_smul, Fintype.card_fin] at hz
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (by norm_num))

#print axioms every_det_zero_from_eight


/-- Direct denumerant count: choose a number of fives, then a number of twos;
the number of ones is forced. -/
def countParts (m : Nat) : Nat :=
  ∑ w ∈ Finset.range (m/5+1), ((m-5*w)/2+1)

private theorem countShift (m : Nat) :
    countParts (m+10) = countParts m + m + 9 := by
  unfold countParts
  have hlen : (m+10)/5+1 = ((m/5+1)+1)+1 := by omega
  rw [hlen, Finset.sum_range_succ', Finset.sum_range_succ']
  have hsum :
      (∑ w ∈ Finset.range (m/5+1), (((m+10)-5*((w+1)+1))/2+1))
      = ∑ w ∈ Finset.range (m/5+1), ((m-5*w)/2+1) := by
    apply Finset.sum_congr rfl
    intro w _
    omega
  rw [hsum]
  omega

theorem countParts_eq_denumerant (m : Nat) : countParts m = denumerant m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m < 10
    · have hm : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 ∨ m=9 := by omega
      rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · have hm : m - 10 + 10 = m := by omega
      have hc := countShift (m-10)
      have hp := polyShift (m-10)
      rw [hm] at hc hp
      rw [hc, ih (m-10) (by omega)]
      unfold denumerant
      rw [hp]
      omega

theorem direct_denumerant_det_zero (n : Nat) (hn : 8 ≤ n) :
    Matrix.det (fun i j : Fin n => (countParts (n * i.val+j.val) : ℚ)) = 0 := by
  simp only [countParts_eq_denumerant]
  exact every_det_zero_from_eight n hn

#print axioms direct_denumerant_det_zero


/-- Integer form of the determinant conjecture for the direct denumerants. -/
theorem integer_denumerant_det_zero (n : Nat) (hn : 8 ≤ n) :
    Matrix.det (fun i j : Fin n => (countParts (n * i.val+j.val) : ℤ)) = 0 := by
  let M : Matrix (Fin n) (Fin n) ℤ := fun i j => countParts (n * i.val+j.val)
  have hh := (Int.castRingHom ℚ).map_det M
  have hM : M.map (Int.castRingHom ℚ) =
      (fun i j : Fin n => (countParts (n * i.val+j.val) : ℚ)) := by
    ext i j
    change (((countParts (n*i.val+j.val) : ℤ) : ℚ)) =
      (countParts (n*i.val+j.val) : ℚ)
    simp
  change (M.det : ℚ) = (M.map (Int.castRingHom ℚ)).det at hh
  rw [hM, direct_denumerant_det_zero n hn] at hh
  exact_mod_cast hh

#print axioms integer_denumerant_det_zero


private def feature4 (k : Fin 4) : Fin 8 :=
  ⟨if k.val = 3 then 7 else k.val, by split <;> omega⟩

private theorem factorFive (n : Nat) (hn : n % 5 = 0) :
    ∃ A : Matrix (Fin n) (Fin 4) ℚ, ∃ B : Matrix (Fin 4) (Fin n) ℚ,
      (20 : ℚ) • denMatrix n = A * B := by
  refine ⟨fun i k => a8 n i (feature4 k), fun k j => b8 n (feature4 k) j, ?_⟩
  rw [factor]
  ext i j
  change (∑ k : Fin 8, a8 n i k * b8 n k j) = (∑ k : Fin 4, a8 n i (feature4 k) * b8 n (feature4 k) j)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  have hm : (n*i.val)%5 = 0 := by simp [Nat.mul_mod n i.val 5, hn]
  simp [feature4, a8, b8, hm]

private theorem factorTen (n : Nat) (hn : n % 5 = 0) (hn2 : n % 2 = 0) :
    ∃ A : Matrix (Fin n) (Fin 3) ℚ, ∃ B : Matrix (Fin 3) (Fin n) ℚ,
      (20 : ℚ) • denMatrix n = A * B := by
  let f : Fin 3 → Fin 8 := fun k => ⟨k.val, by omega⟩
  refine ⟨fun i k => a8 n i (f k), fun k j => b8 n (f k) j, ?_⟩
  rw [factor]
  ext i j
  change (∑ k : Fin 8, a8 n i k * b8 n k j) = (∑ k : Fin 3, a8 n i (f k) * b8 n (f k) j)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  have hm : (n*i.val)%5 = 0 := by simp [Nat.mul_mod n i.val 5, hn]
  have hm2 : (n*i.val)%2 = 0 := by simp [Nat.mul_mod n i.val 2, hn2]
  simp [f, a8, b8, hm, hm2]

theorem exact_rank_bound (n : Nat) :
    (denMatrix n).rank ≤ 3 + (if n % 2 = 0 then 0 else 1) +
      (if n % 5 = 0 then 0 else 4) := by
  have h20 : (20 : ℚ) ∈ nonZeroDivisors ℚ := by norm_num [mem_nonZeroDivisors_iff_ne_zero]
  rw [← Matrix.rank_smul_of_mem_nonZeroDivisors (denMatrix n) h20]
  by_cases h5 : n%5=0 <;> by_cases h2 : n%2=0
  · obtain ⟨A,B,h⟩ := factorTen n h5 h2
    rw [h]
    simpa [h5, h2] using (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_width A)
  · obtain ⟨A,B,h⟩ := factorFive n h5
    rw [h]
    simpa [h5, h2] using (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_width A)
  · obtain ⟨A,B,h⟩ := factorEven n h2
    rw [h]
    simpa [h5, h2] using (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_width A)
  · rw [factor]
    simpa [h5, h2] using (Matrix.rank_mul_le_left (a8 n) (b8 n)).trans (Matrix.rank_le_width (a8 n))

#print axioms exact_rank_bound

end A119537
