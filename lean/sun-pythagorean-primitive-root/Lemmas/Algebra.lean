import Spec

namespace Sun

variable {p a b c A r t : ℕ}

theorem scale (h : Triangle a b c A) (ht : 0 < t) :
    Triangle (t*a) (t*b) (t*c) (A*t^2) := by
  obtain ⟨ha,hab,hbc,he,har⟩ := h
  refine ⟨Nat.mul_pos ht ha, Nat.mul_lt_mul_of_pos_left hab ht,
    Nat.mul_lt_mul_of_pos_left hbc ht, ?_, ?_⟩
  · rw [mul_pow, mul_pow, mul_pow, ← mul_add, he]
  · calc
      _ = t^2*(a*b) := by ring
      _ = _ := by rw [har]; ring

theorem odd_triangle (n : ℕ) (hn : 0 < n) :
    Triangle (2*n+1) (2*(n+1)*n) ((n+1)^2+n^2) ((2*n+1)*(n+1)*n) := by
  refine ⟨by omega, ?_, ?_, by ring, by ring⟩ <;> nlinarith

theorem cast_ne [Fact p.Prime] (ha : 0 < a) (hp : a < p) : (a : ZMod p) ≠ 0 :=
  fun h => (Nat.not_le_of_gt hp) (Nat.le_of_dvd ha ((ZMod.natCast_zmod_eq_zero_iff_dvd a p).mp h))

theorem construct [Fact p.Prime] (hp : 60 < p) (hr : Least p r) :
    ∃ a b c A, Triangle a b c A ∧ NR p A ∧ c ≤ cap r := by
  obtain ⟨hr,hrp,⟨rn,re⟩,small⟩ := hr
  by_cases two : r = 2
  · subst r
    by_cases h : (↑(30 : ℕ) : ZMod p)^((p-1)/2) = 1
    · refine ⟨8,15,17,60,by unfold Triangle; decide,
        ⟨cast_ne (by decide) hp, ?_⟩,by decide⟩
      rw [show 60 = (2:ℕ)*30 by decide, Nat.cast_mul, mul_pow, h, mul_one]
      exact re
    · exact ⟨5,12,13,30,by unfold Triangle; decide,
        ⟨cast_ne (by decide) (by omega), h⟩, by decide⟩
  have odd : r % 2 = 1 := by
    by_cases hh : r % 2 = 1
    · exact hh
    exfalso
    apply re
    have eq : r = 2*(r/2) := by omega
    conv_lhs => arg 1; arg 1; rw [eq]
    rw [Nat.cast_mul, mul_pow, small 2 (by decide) (by omega),
      small (r/2) (by omega) (by omega), mul_one]
  obtain ⟨n, hn, rfl⟩ : ∃ n, 0 < n ∧ r = 2*n+1 := ⟨r/2, by omega, by omega⟩
  refine ⟨_,_,_,_,odd_triangle n hn, ⟨?_,?_⟩,?_⟩
  · rw [Nat.cast_mul, Nat.cast_mul]
    exact mul_ne_zero (mul_ne_zero rn (cast_ne (by omega) (by omega)))
      (cast_ne hn (by omega))
  · rw [Nat.cast_mul, Nat.cast_mul, mul_pow, mul_pow,
      small (n+1) (by omega) (by omega), small n hn (by omega), mul_one, mul_one]
    exact re
  · apply le_trans _ (le_max_right _ _)
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
    exact le_of_eq (by ring)

theorem fermat [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) : x^(p-1) = 1 := by
  let u := Units.mk0 x hx
  have e : u^(p-1) = 1 := by
    have card : Fintype.card (ZMod p)ˣ = p-1 := by rw [Fintype.card_units, ZMod.card]
    rw [← card, pow_card_eq_one]
  simpa [u] using congrArg (fun z : (ZMod p)ˣ => (z : ZMod p)) e

theorem nonsquare [hp : Fact p.Prime] (h : 7 < p) (ha : NR p A) :
    ¬ ∃ x : ZMod p, (A : ZMod p) = x^2 := by
  rintro ⟨x,hx⟩
  have odd := hp.out.eq_two_or_odd
  have nz : x ≠ 0 := by
    intro e
    exact ha.1 (by rw [hx,e]; simp)
  apply ha.2
  rw [hx, ← pow_mul, show 2*((p-1)/2) = p-1 by omega, fermat nz]

theorem primitive [hp : Fact p.Prime] (h : 7 < p) (ha : NR p A) (ht : 0 < t)
    (tp : t < p) (tests : ∀ q ∈ Q p, Pass p A t q) :
    orderOf (↑(A*t^2) : ZMod p) = p-1 := by
  have nt := cast_ne ht tp
  have nz : (↑(A*t^2) : ZMod p) ≠ 0 := by
    rw [Nat.cast_mul, Nat.cast_pow]; exact mul_ne_zero ha.1 (pow_ne_zero _ nt)
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega : 0 < p-1) (fermat nz)
  intro q pr dvd
  by_cases eq : q = 2
  · subst q
    have odd := hp.out.eq_two_or_odd
    rw [Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul,
      show 2*((p-1)/2) = p-1 by omega, fermat nt, mul_one]
    exact ha.2
  · exact tests q (Finset.mem_erase.mpr ⟨eq,Nat.mem_primeFactors.mpr ⟨pr,dvd,by omega⟩⟩)

theorem finish [Fact p.Prime] (hp : 7 < p) (tri : Triangle a b c A) (ha : NR p A)
    (ht : 0 < t) (bound : t ≤ (p-1)/c) (tests : ∀ q ∈ Q p, Pass p A t q) :
    Target p := by
  have cp : 0 < c := tri.1.trans (tri.2.1.trans tri.2.2.1)
  have ct := (Nat.le_div_iff_mul_le cp).mp bound
  have tp := Nat.le_mul_of_pos_right t cp
  obtain ⟨h1,h2,h3,h4,h5⟩ := scale tri ht
  refine ⟨_,_,_,h1,h2,h3,by omega,h4,⟨_,h5⟩,?_⟩
  rw [h5, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact primitive hp ha ht (by omega) tests

end Sun
