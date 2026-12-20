import Lean

/-! Formal proof of the linear bounds in the manuscript on OEIS A167493.
The lower inequality is written after multiplying by two, avoiding rounding. -/
namespace A167493

def a : Nat → Nat
  | 0 => 0
  | 1 => 2
  | n+2 => a (n+1) +
      (if (n+2) % 2 = 1 then Nat.gcd (n+2) (a (n+1))
       else Nat.gcd n (a (n+1)))

theorem successor {n : Nat} (hn : 1 ≤ n) :
    a (n+1) = a n +
      (if (n+1) % 2 = 1 then Nat.gcd (n+1) (a n)
       else Nat.gcd (n-1) (a n)) := by
  cases n with
  | zero => omega
  | succ n => rfl

private theorem oddDvd {d m : Nat} (hm : m % 2 = 1) (hd : d ∣ m) :
    d % 2 = 1 := by
  by_cases h : d % 2 = 1
  · exact h
  · have heven : d % 2 = 0 := by omega
    have ht : 2 ∣ m := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero heven) hd
    have := Nat.mod_eq_zero_of_dvd ht
    omega

private theorem parityShift (k : Nat) : a (k+2) % 2 = (k+2) % 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h : 1 ≤ k+2 := by omega
    change a (k+2+1) % 2 = (k+2+1) % 2
    rw [successor h]
    by_cases ho : (k+2+1) % 2 = 1
    · rw [if_pos ho]
      have hg := oddDvd ho (Nat.gcd_dvd_left (k+2+1) (a (k+2)))
      rw [Nat.add_mod]
      omega
    · rw [if_neg ho]
      have hp : a (k+2) % 2 = 1 := by omega
      have hg := oddDvd hp (Nat.gcd_dvd_right (k+2-1) (a (k+2)))
      rw [Nat.add_mod]
      omega

theorem parity {n : Nat} (hn : 2 ≤ n) : a n % 2 = n % 2 := by
  have h : n - 2 + 2 = n := by omega
  simpa only [h] using parityShift (n-2)

private theorem stepBounds {n : Nat} (hn : 5 ≤ n)
    (hl : 3*n-3 ≤ 2*a n) (hu : a n ≤ 2*n-3) :
    3*(n+1)-3 ≤ 2*a (n+1) ∧ a (n+1) ≤ 2*(n+1)-3 := by
  have hsucc := successor (show 1 ≤ n by omega)
  let T := 2*(n+1) - a n
  have hT : 5 ≤ T := by dsimp [T]; omega
  have hTsum : T + a n = 2*(n+1) := by dsimp [T]; omega
  have hp := parity (show 2 ≤ n by omega)
  rw [hsucc]
  by_cases ho : (n+1) % 2 = 1
  · rw [if_pos ho]
    let d := Nat.gcd (n+1) (a n)
    change 3*(n+1)-3 ≤ 2*(a n+d) ∧ a n+d ≤ 2*(n+1)-3
    have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
    have hda : d ∣ a n := Nat.gcd_dvd_right _ _
    have hdn : d ∣ n+1 := Nat.gcd_dvd_left _ _
    have hTform : T = 2*(n+1) - a n := rfl
    have hdT : d ∣ T := by
      rw [hTform, Nat.mul_comm]
      exact Nat.dvd_sub (Nat.dvd_mul_right_of_dvd hdn 2) hda
    have hdodd : d % 2 = 1 := oddDvd ho hdn
    have hTeven : T % 2 = 0 := by omega
    obtain ⟨m, hm⟩ := hdT
    have hm2 : 2 ≤ m := by
      by_cases hm2 : 2 ≤ m
      · exact hm2
      · have hz : m = 0 ∨ m = 1 := by omega
        rcases hz with rfl | rfl
        · simp at hm
          omega
        · simp at hm
          omega
    have hhalf : d*2 ≤ T := by
      rw [hm]
      exact Nat.mul_le_mul_left d hm2
    constructor <;> omega
  · rw [if_neg ho]
    let d := Nat.gcd (n-1) (a n)
    change 3*(n+1)-3 ≤ 2*(a n+d) ∧ a n+d ≤ 2*(n+1)-3
    have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
    have hda : d ∣ a n := Nat.gcd_dvd_right _ _
    have hdn : d ∣ n-1 := Nat.gcd_dvd_left _ _
    have hTsub : T-4 = (n-1)*2 - a n := by omega
    have hdT : d ∣ T-4 := by
      rw [hTsub]
      exact Nat.dvd_sub (Nat.dvd_mul_right_of_dvd hdn 2) hda
    have hdle : d ≤ T-4 := Nat.le_of_dvd (by omega) hdT
    constructor
    · by_cases he : 2*a n = 3*n-3
      · let u := (n-1)/2
        have hnform : n-1 = u*2 := by dsimp [u]; omega
        have haform : a n = u*3 := by dsimp [u]; omega
        have hu2 : 2 ≤ u := by dsimp [u]; omega
        have hud : u ∣ d := Nat.dvd_gcd ⟨2, hnform⟩ ⟨3, haform⟩
        have := Nat.le_of_dvd hdpos hud
        omega
      · omega
    · omega

private theorem shiftedBounds (k : Nat) :
    3*(k+5)-3 ≤ 2*a (k+5) ∧ a (k+5) ≤ 2*(k+5)-3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h := stepBounds (show 5 ≤ k+5 by omega) ih.1 ih.2
    have he : k+5+1 = k+1+5 := by omega
    simpa only [he] using h

/-- Both manuscript bounds, with the lower rational inequality represented by
cross multiplication. -/
theorem linearBounds (n : Nat) (hn : 4 < n) :
    3*n-3 ≤ 2*a n ∧ a n ≤ 2*n-3 := by
  have h : n-5+5 = n := by omega
  simpa only [h] using shiftedBounds (n-5)

end A167493

#print axioms A167493.linearBounds
