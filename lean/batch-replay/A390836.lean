import Lean

namespace A390836

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * factorial n

def sumDivUpTo (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => sumDivUpTo n k + (if n % (k+1) = 0 then k+1 else 0)

def sigma (n : Nat) := sumDivUpTo n n

def cancelFactor (n : Nat) := (factorial n).gcd (sigma n)
def numerator (n : Nat) := factorial n / cancelFactor n
def denominator (n : Nat) := sigma n / cancelFactor n

theorem factorial_pos (n : Nat) : 0 < factorial n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (by omega) ih

theorem sigma_le (n : Nat) : sigma n ≤ n*n := by
  have h (k : Nat) (hk : k ≤ n) : sumDivUpTo n k ≤ k*n := by
    induction k with
    | zero => simp [sumDivUpTo]
    | succ k ih =>
      have hb := ih (by omega)
      rw [sumDivUpTo, Nat.succ_mul]
      split <;> omega
  exact h n (Nat.le_refl n)

theorem power_dvd_factorial (p n : Nat) : p^(n/p) ∣ factorial n := by
  induction n with
  | zero => simp [factorial]
  | succ n ih =>
    rw [Nat.succ_div, factorial]
    split
    next h =>
      rw [Nat.pow_succ, Nat.mul_comm (p ^ (n / p)) p]
      exact Nat.mul_dvd_mul h ih
    next h =>
      rw [Nat.add_zero]
      simpa [Nat.mul_comm (n+1) (factorial n)] using Nat.dvd_mul_right_of_dvd ih (n+1)

theorem mul_prime_two {a b : Nat} (h : 2 ∣ a*b) : 2 ∣ a ∨ 2 ∣ b := by
  simp only [Nat.dvd_iff_mod_eq_zero] at *
  rw [Nat.mul_mod a b] at h
  by_cases ha' : a % 2 = 0
  · exact Or.inl ha'
  by_cases hb' : b % 2 = 0
  · exact Or.inr hb'
  have ha : a % 2 = 1 := by omega
  have hb : b % 2 = 1 := by omega
  simp [ha,hb] at h

theorem mul_prime_three {a b : Nat} (h : 3 ∣ a*b) : 3 ∣ a ∨ 3 ∣ b := by
  simp only [Nat.dvd_iff_mod_eq_zero] at *
  rw [Nat.mul_mod a b] at h
  by_cases ha' : a % 3 = 0
  · exact Or.inl ha'
  by_cases hb' : b % 3 = 0
  · exact Or.inr hb'
  have ha : a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha,hb] at h

theorem power_split {p : Nat} (hp : 0 < p)
    (prime : ∀ {a b : Nat}, p ∣ a*b → p ∣ a ∨ p ∣ b)
    (k a b : Nat) (h : p^k ∣ a*b) :
    ∃ i j : Nat, i+j=k ∧ p^i ∣ a ∧ p^j ∣ b := by
  induction k generalizing a b with
  | zero => exact ⟨0,0,rfl,by simp,by simp⟩
  | succ k ih =>
    have hpc : p ∣ a*b := Nat.dvd_trans (by simpa using Nat.pow_dvd_pow p (show 1 ≤ k+1 by omega)) h
    rw [Nat.pow_succ] at h
    rcases prime hpc with ha | hb
    · obtain ⟨a',ha⟩ := ha
      have hd : p^k ∣ a'*b := Nat.dvd_of_mul_dvd_mul_left hp (by
        simpa [ha, Nat.mul_assoc, Nat.mul_comm (p^k) p] using h)
      obtain ⟨i,j,hij,hi,hj⟩ := ih a' b hd
      refine ⟨i+1,j,by omega,?_,hj⟩
      rw [ha, Nat.pow_succ, Nat.mul_comm (p^i) p]
      exact Nat.mul_dvd_mul_left p hi
    · obtain ⟨b',hb⟩ := hb
      have hd : p^k ∣ a*b' := Nat.dvd_of_mul_dvd_mul_left hp (by
        simpa [hb, ← Nat.mul_assoc, Nat.mul_comm a p, Nat.mul_comm (p^k) p] using h)
      obtain ⟨i,j,hij,hi,hj⟩ := ih a b' hd
      refine ⟨i,j+1,by omega,hi,?_⟩
      rw [hb, Nat.pow_succ, Nat.mul_comm (p^j) p]
      exact Nat.mul_dvd_mul_left p hj


theorem sigma_pos (n : Nat) (hn : n > 0) : sigma n > 0 := by
  cases n with
  | zero => omega
  | succ n => simp [sigma, sumDivUpTo]; omega

theorem two_growth (t : Nat) : (25+2*t)^2 < 2^(10+t) := by
  induction t with
  | zero => decide
  | succ t ih =>
    let x : Nat := 25+2*t
    have hx : 25 ≤ x := by dsimp [x]; omega
    have hlin : 5*x ≤ x*x := Nat.mul_le_mul_right x (by omega)
    have hstep : (x+2)^2 ≤ 2*(x^2) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add]
      omega
    have e1 : 25+2*(t+1) = x+2 := by dsimp [x]; omega
    have e2 : 10+(t+1) = (10+t)+1 := by omega
    rw [e1,e2,Nat.pow_succ 2 (10+t)]
    have hlt := Nat.mul_lt_mul_of_pos_left ih (show 0 < 2 by decide)
    simpa only [Nat.mul_comm (2^(10+t)) 2] using Nat.lt_of_le_of_lt hstep hlt

theorem three_growth (t : Nat) : (26+3*t)^2 < 3^(8+t) := by
  induction t with
  | zero => decide
  | succ t ih =>
    let x : Nat := 26+3*t
    have hx : 26 ≤ x := by dsimp [x]; omega
    have hlin : 7*x ≤ x*x := Nat.mul_le_mul_right x (by omega)
    have hstep : (x+3)^2 ≤ 3*(x^2) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add]
      omega
    have e1 : 26+3*(t+1) = x+3 := by dsimp [x]; omega
    have e2 : 8+(t+1) = (8+t)+1 := by omega
    rw [e1,e2,Nat.pow_succ 3 (8+t)]
    have hlt := Nat.mul_lt_mul_of_pos_left ih (show 0 < 3 by decide)
    simpa only [Nat.mul_comm (3^(8+t)) 3] using Nat.lt_of_le_of_lt hstep hlt

theorem sigma_lt_two (n : Nat) (hn : 24 ≤ n) : sigma n < 2^(n/2-2) := by
  have he : 10 + (n/2-12) = n/2-2 := by omega
  have hx : n ≤ 25 + 2*(n/2-12) := by omega
  have h := two_growth (n/2-12)
  rw [he] at h
  have hb := Nat.mul_le_mul hx hx
  rw [Nat.pow_two] at h
  exact Nat.lt_of_le_of_lt (Nat.le_trans (sigma_le n) hb) h

theorem sigma_lt_three (n : Nat) (hn : 24 ≤ n) : sigma n < 3^(n/3) := by
  have he : 8 + (n/3-8) = n/3 := by omega
  have hx : n ≤ 26 + 3*(n/3-8) := by omega
  have h := three_growth (n/3-8)
  rw [he] at h
  have hb := Nat.mul_le_mul hx hx
  rw [Nat.pow_two] at h
  exact Nat.lt_of_le_of_lt (Nat.le_trans (sigma_le n) hb) h

theorem tail (n : Nat) (hn : 24 ≤ n) : 24 ∣ numerator n := by
  have hc : cancelFactor n ∣ factorial n := Nat.gcd_dvd_left _ _
  have hd : cancelFactor n ∣ sigma n := Nat.gcd_dvd_right _ _
  have he : cancelFactor n * numerator n = factorial n := Nat.mul_div_cancel' hc
  have hs : 0 < sigma n := sigma_pos n (by omega)
  have h2 : 2^(n/2) ∣ cancelFactor n * numerator n := he ▸ power_dvd_factorial 2 n
  have h3 : 3^(n/3) ∣ cancelFactor n * numerator n := he ▸ power_dvd_factorial 3 n
  obtain ⟨i,j,hij,hi,hj⟩ := power_split (p:=2) (by decide) (@mul_prime_two) (n/2) _ _ h2
  obtain ⟨k,l,hkl,hk,hl⟩ := power_split (p:=3) (by decide) (@mul_prime_three) (n/3) _ _ h3
  have hb2 := Nat.le_of_dvd hs (Nat.dvd_trans hi hd)
  have hb3 := Nat.le_of_dvd hs (Nat.dvd_trans hk hd)
  have hi_lt : i < n/2-2 := by
    by_cases h : n/2-2 ≤ i
    · have hh := Nat.pow_le_pow_right (n:=2) (by decide) h
      have hs2 := sigma_lt_two n hn
      omega
    · omega
  have hk_lt : k < n/3 := by
    by_cases h : n/3 ≤ k
    · have hh := Nat.pow_le_pow_right (n:=3) (by decide) h
      have hs3 := sigma_lt_three n hn
      omega
    · omega
  have h8 : 8 ∣ numerator n := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 3 ≤ j by omega)) hj
  have h3' : 3 ∣ numerator n := Nat.dvd_trans (Nat.pow_dvd_pow 3 (show 1 ≤ l by omega)) hl
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 8 3) h8 h3'




theorem reduced_coprime (n : Nat) : Nat.Coprime (numerator n) (denominator n) :=
  Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (factorial_pos n))

def termAtInput (n : Nat) : Option (Nat × Nat × Nat) :=
  if 1 < denominator n then some (n, numerator n, denominator n) else none

/-- Retained entries among inputs 1 through N, in ascending input order. -/
def retained (N : Nat) : List (Nat × Nat × Nat) :=
  (List.range' 1 N).filterMap termAtInput

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem exactSmall :
    retained 23 = [(2,2,3),(3,3,2),(4,24,7),(9,362880,13),(16,20922789888000,31)] := by
  decide +revert

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem finite_checked : ∀ n : Fin 24, 4 ≤ n.val → 1 < denominator n.val → (numerator n.val) % 24 = 0 := by
  decide +revert

theorem divisible_of_retained_ge_four (n : Nat) (hn : 4 ≤ n)
    (hret : 1 < denominator n) : 24 ∣ numerator n := by
  by_cases h : 24 ≤ n
  · exact tail n h
  · exact Nat.dvd_of_mod_eq_zero (finite_checked ⟨n, by omega⟩ hn hret)

/-- The first three retained numerators are 2, 3, 24, and every retained input
    from the third input 4 onward gives a multiple of 24. -/
theorem article :
    retained 23 = [(2,2,3),(3,3,2),(4,24,7),(9,362880,13),(16,20922789888000,31)] ∧
    (∀ n : Nat, 4 ≤ n → 1 < denominator n → 24 ∣ numerator n) :=
  ⟨exactSmall, divisible_of_retained_ge_four⟩

#print axioms A390836.article
#print axioms A390836.reduced_coprime
end A390836
