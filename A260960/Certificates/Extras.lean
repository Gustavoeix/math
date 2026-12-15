import Lemmas.Factors
import Lemmas.Sieve

namespace Sun
open Finset

theorem autocorrelation (H t : ℕ) :
    ((range (H+1)).filter (fun i => i+t ≤ H)).card = H+1-t := by
  have e : (range (H+1)).filter (fun i => i+t ≤ H) = range (H+1-t) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [e,card_range]

theorem total_weight (p A H : ℕ) : mass p A H ∅ = H*(H+1) := by
  have e : Icc 1 H = (range (H+1)).erase 0 := by
    ext i
    simp only [mem_Icc,mem_erase,mem_range]
    omega
  have aux : (∑ i ∈ Icc 1 H, i) * 2 = (H+1)*H := by
    rw [e, Finset.sum_erase (range (H+1)) (f := fun i => i) (a := 0) rfl,
      sum_range_id_mul_two, Nat.add_sub_cancel]
  have a : (∑ i ∈ Icc 1 H, (H+1-i)) + (∑ i ∈ Icc 1 H, i) = H*(H+1) := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _i ∈ Icc 1 H, (H+1) :=
        sum_congr rfl (fun i hi => Nat.sub_add_cancel ((mem_Icc.mp hi).2.trans (by omega)))
      _ = _ := by simp [Nat.card_Icc]
  simp [mass,weight,← mul_sum]
  rw [mul_comm (H+1)] at aux
  omega

def mediumRows : List (ℕ × ℕ × ℕ) := [
  (3,0,1),
  (7,1,1),
  (31,3,1),
  (211,139,23),
  (2311,1097,109),
  (30031,37377,2449),
  (510511,197641,9157),
  (9699691,17998691,610847),
  (223092871,241742169,6216433),
  (6469693231,16066063777,323370969),
  (200560490131,280833313591,4473108917),
  (7420738134811,23154964338939,297583311503),
  (304250263527211,394648438379405,4221160306679)]

theorem medium_coefficients : ∀ k : Fin 13,
    let row := mediumRows[k.val]?.getD (0,0,0)
    row.1 = floorP k ∧ 0 < row.2.2 ∧ 0 < (coeff k).2 ∧
    row.2.1*(coeff k).2 = row.2.2*(coeff k).1 ∧
    check ⟨2000001,10^20,11⟩ k = true ∧
    (k.val < 12 → check ⟨1000000001,10^20,37⟩ k = true) := by decide +kernel

theorem medium_stop : 10^9 < floorP 9 ∧ (2*685*2^12)^2 < floorP 12-1 ∧
    (2*61*2^10)^2 < floorP 10-1 := by decide +kernel

/-- Common denominator 3^8 times 8! for the degree-eight exponential sum. -/
theorem taylor8 :
    (10 : ℕ)*3^8*40320 <
    ((List.range 9).map (fun i => 7^i * 3^(8-i) * (40320 / i.factorial))).sum := by
  decide +kernel

theorem odd_count : (before 256).length = 53 := by decide +kernel

end Sun
