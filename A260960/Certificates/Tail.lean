import Certificates.Intervals

namespace Sun

/- An integer decade argument replaces real differentiation. -/
set_option maxHeartbeats 800000 in
theorem growth (m : ℕ) (hm : 74 ≤ m) :
    (2^44 : ℕ)^14 * (3*(m+1))^56 < (10^m)^5 := by
  induction m, hm using Nat.le_induction with
  | base => decide +kernel
  | succ m hm ih =>
    have h := Nat.pow_le_pow_left (show 10*(3*(m+1+1)) ≤ 11*(3*(m+1)) by omega) 56
    rw [mul_pow 10, mul_pow 11] at h
    apply Nat.lt_of_mul_lt_mul_right (a := 10^56)
    calc
      _ = (2^44)^14 * (10^56*(3*(m+1+1))^56) := by rw [Nat.mul_comm (10^56), ← Nat.mul_assoc]
      _ ≤ (2^44)^14 * (11^56*(3*(m+1))^56) := Nat.mul_le_mul_left _ h
      _ = (2^44)^14 * (3*(m+1))^56 * 11^56 := by rw [Nat.mul_comm (11^56), ← Nat.mul_assoc]
      _ < (10^m)^5 * 11^56 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ ≤ (10^m)^5 * (10^5*10^56) := Nat.mul_le_mul_left _ (by decide)
      _ = _ := by rw [pow_succ 10 m, mul_pow, mul_assoc]

theorem tail {m p c W : ℕ} (hm : 74 ≤ m) (hp : 10^m ≤ p)
    (hc : 0 < c) (cu : c ≤ (3*(m+1))^4) (wp : 0 < W) (hw : W^7 ≤ (2^42)^7*p) :
    Beats p ((p-1)/c) W 1 := by
  have pp : 0 < p := lt_of_lt_of_le (Nat.pow_pos (by decide)) hp
  have h : (4*c)^14*(W^2*p)^7 < p^14 := by
    calc
      _ = 4^14*c^14*(W^7)^2*p^7 := by ring
      _ ≤ 4^14*((3*(m+1))^4)^14*((2^42)^7*p)^2*p^7 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left cu 14)) (Nat.pow_le_pow_left hw 2))
      _ = (2^44)^14*(3*(m+1))^56*p^9 := by generalize 3*(m+1) = x; ring
      _ < p^5*p^9 := Nat.mul_lt_mul_of_pos_right
        (lt_of_lt_of_le (growth m hm) (Nat.pow_le_pow_left hp 5)) (Nat.pow_pos pp)
      _ = _ := by ring
  have cp : 4*c < p := by
    have pos : 0 < (W^2*p)^7 := Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (by omega)) pp)
    by_contra! hn
    exact (not_lt_of_ge ((Nat.pow_le_pow_left hn 14).trans (Nat.le_mul_of_pos_right _ pos))) h
  let H := (p-1)/c
  have lb : p ≤ 4*c*H := by
    have : c*H+(p-1)%c = p-1 := Nat.div_add_mod _ _
    have := Nat.mod_lt (p-1) hc
    rw [mul_assoc]
    omega
  change W^2*p < H^2*1^2
  rw [one_pow, mul_one]
  by_contra! bad
  have y := Nat.pow_le_pow_left lb 14
  rw [mul_pow, show H^14 = (H^2)^7 by ring] at y
  exact (not_lt_of_ge (y.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bad 7)))) h

end Sun
