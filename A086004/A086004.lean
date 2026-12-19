import Lean

/-!
A086004: exact rotate-and-add upper bound and the published sharpness example.
`Step` uses equal-width decimal blocks (the radix is 10^(m+1)); a swapped block may begin with zero. `no_six` is the universal upper bound. `sharp` certifies every primality and transition in the existing A261458 example. Finite primality is by reduction in the Lean kernel; no native computation or external theorem is assumed.
-/

namespace A086004

def Prime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ a b : Nat, n = a * b → a = 1 ∨ b = 1

def Rad (m : Nat) : Nat := 10 ^ (m + 1)
def Pack (d a b c : Nat) : Nat := (10 * a + b) * d + c
def Out (d a b c : Nat) : Nat := (10 * (a + c) + 2 * b) * d + (a + c)

def Blocks (m n a b c : Nat) : Prop :=
  10 ^ m ≤ a ∧ a < Rad m ∧ b < 10 ∧ c < Rad m ∧
  n = Pack (Rad m) a b c

inductive Step : Nat → Nat → Prop where
  | single (n : Nat) (short : n < 10) : Step n (2 * n)
  | even (m a c : Nat) (leftLow : 10 ^ m ≤ a) (leftHigh : a < Rad m)
      (rightHigh : c < Rad m) :
      Step (a * Rad m + c) ((Rad m + 1) * (a + c))
  | odd (m n a b c : Nat) (block : Blocks m n a b c) :
      Step n (Out (Rad m) a b c)

theorem rad_eq (m : Nat) : Rad m = 10 * 10 ^ m := by
  simp [Rad, Nat.pow_succ, Nat.mul_comm]

theorem rad_pos (m : Nat) : 0 < Rad m := by
  exact Nat.pow_pos (by decide)

theorem pack_upper {d a b c : Nat} (ha : a < d) (hb : b < 10) (hc : c < d) :
    Pack d a b c < (10 * d) * d := by
  have h1 : (10 * a + b + 1) * d ≤ (10 * d) * d :=
    Nat.mul_le_mul_right d (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  unfold Pack
  omega

theorem pack_lower {m n a b c : Nat} (h : Blocks m n a b c) :
    Rad m * Rad m ≤ n := by
  obtain ⟨ha, _, _, _, rfl⟩ := h
  have h1 : Rad m ≤ 10 * a + b := by rw [rad_eq]; omega
  have h2 := Nat.mul_le_mul_right (Rad m) h1
  unfold Pack
  omega

theorem blocks_upper {m n a b c : Nat} (h : Blocks m n a b c) :
    n < (10 * Rad m) * Rad m := by
  obtain ⟨_, ha, hb, hc, rfl⟩ := h
  exact pack_upper ha hb hc

theorem split_pack (d a b c : Nat) :
    Out d a b c = Pack d a b c + Pack d c b a := by
  simp only [Out, Pack, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
  omega

theorem prime_step_odd {n s : Nat} (hn : Prime n) (hs : Prime s) (step : Step n s) :
    ∃ m a b c, Blocks m n a b c ∧ s = Out (Rad m) a b c := by
  cases step with
  | single n short =>
      exfalso
      rcases hs.2 2 n rfl with h | h <;> have hh := hn.1 <;> omega
  | even m a c lo hi hc =>
      exfalso
      have hd := rad_pos m
      rcases hs.2 (Rad m + 1) (a + c) rfl with h | h
      · omega
      · have hl : 0 < 10 ^ m := Nat.pow_pos (by decide)
        have ha : a = 1 := by omega
        have hcz : c = 0 := by omega
        subst a
        subst c
        simp only [Nat.one_mul, Nat.add_zero] at hn
        have he : Rad m = 2 * (5 * 10 ^ m) := by rw [rad_eq, ← Nat.mul_assoc]
        rcases hn.2 2 (5 * 10 ^ m) he with h | h <;> omega
  | odd m n a b c h =>
      exact ⟨m, a, b, c, h, rfl⟩

theorem square_rad (m : Nat) : Rad m * Rad m = 10 ^ (2*m + 2) := by
  unfold Rad
  rw [← Nat.pow_add]
  congr 1
  omega

theorem ten_square_rad (m : Nat) : (10 * Rad m) * Rad m = 10 ^ (2*m + 3) := by
  rw [Nat.mul_assoc, square_rad, ← Nat.pow_succ']

theorem same_size {m m' n a b c x y z : Nat} (h : Blocks m n a b c)
    (h' : Blocks m' (Out (Rad m) a b c) x y z) : m = m' := by
  have hnlo := pack_lower h
  have hnhi := blocks_upper h
  have hslo := pack_lower h'
  have hshi := blocks_upper h'
  rw [square_rad] at hnlo hslo
  rw [ten_square_rad] at hnhi hshi
  have hrots := pack_upper h.2.2.2.1 h.2.2.1 h.2.1
  rw [ten_square_rad] at hrots
  have hsum := split_pack (Rad m) a b c
  rw [← h.2.2.2.2] at hsum
  rcases Nat.lt_trichotomy m m' with hlt | he | hgt
  · have hp := Nat.pow_le_pow_right (n := 10) (by decide)
          (show 2*m + 4 ≤ 2*m'+2 by omega)
    rw [show 2*m+4 = (2*m+3)+1 by omega, Nat.pow_succ] at hp
    have hnaux : Out (Rad m) a b c < 10 ^ (2*m+3) * 10 := by omega
    omega
  · exact he
  · have hp := Nat.pow_le_pow_right (n := 10) (by decide)
          (show 2*m'+3 ≤ 2*m+2 by omega)
    omega

theorem pack_inj {d a b c x y z : Nat} (hd : 0 < d) (hb : b < 10) (hy : y < 10)
     (hc : c < d) (hz : z < d) (he : Pack d a b c = Pack d x y z) :
     a = x ∧ b = y ∧ c = z := by
  unfold Pack at he
  have hC := congrArg (fun t : Nat => t % d) he
  simp only [Nat.mul_add_mod_of_lt hc, Nat.mul_add_mod_of_lt hz] at hC
  have hQ := congrArg (fun t : Nat => t / d) he
  simp only [Nat.mul_comm _ d, Nat.mul_add_div hd,
    Nat.div_eq_of_lt hc, Nat.div_eq_of_lt hz, Nat.add_zero] at hQ
  omega

theorem digit_step {m a b c x y z : Nat}
    (h' : Blocks m (Out (Rad m) a b c) x y z) :
    x = a+c+b/5 ∧ y = 2*b%10 ∧ z = a+c := by
  let d := Rad m
  have hd : 0 < d := rad_pos m
  have hlo : Pack d x y z < (10*d)*d := by
    exact pack_upper h'.2.1 h'.2.2.1 h'.2.2.2.1
  have hu : a+c < d := by
    apply Nat.lt_of_not_ge
    intro hh
    have hbound := Nat.mul_le_mul_right d
      (show 10*d ≤ 10*(a+c)+2*b from by omega)
    have hh' := h'.2.2.2.2
    unfold Out at hh'
    change (10*(a+c)+2*b)*d+(a+c) = Pack d x y z at hh'
    omega
  have hh : 2*b = 10*(b/5) + 2*b%10 := by omega
  have hh' : 10*(a+c)+2*b = 10*(a+c+b/5)+2*b%10 := by omega
  have hpack : Out d a b c = Pack d (a+c+b/5) (2*b%10) (a+c) := by
    unfold Out Pack
    rw [hh']
  exact pack_inj hd h'.2.2.1 (Nat.mod_lt _ (by decide))
      h'.2.2.2.1 hu (h'.2.2.2.2.symm.trans hpack)

theorem out_parity (d a b c : Nat) : Out d a b c % 2 = (a+c)%2 := by
  simp only [Out, Nat.add_mul, Nat.mul_assoc]
  omega

theorem odd_prime {p : Nat} (hp : Prime p) (h2 : 2 < p) : p % 2 = 1 := by
  by_cases h : p % 2 = 1
  · exact h
  · have he : p = 2 * (p/2) := by omega
    rcases hp.2 2 (p/2) he with h' | h' <;> omega

theorem two_step_high {m n a b c x y z s t : Nat}
    (h0 : Blocks m n a b c) (h : s = Out (Rad m) a b c) (h' : Blocks m s x y z)
    (ht : t = Out (Rad m) x y z) (prime_t : Prime t) :
    5 ≤ b ∧ y = 2*b-10 := by
  have hsmall := pack_lower h'
  rw [h] at h'
  obtain ⟨hA,hB,hC⟩ := digit_step h'
  have hd : 10 ≤ Rad m := by
    rw [rad_eq]
    have hpow : 0 < 10 ^ m := Nat.pow_pos (by decide)
    omega
  have hdd : 100 ≤ Rad m * Rad m := by
    exact Nat.mul_le_mul hd hd
  have tge : s ≤ t := by
    rw [ht, split_pack, ← h'.2.2.2.2, ← h]
    omega
  have toh := odd_prime prime_t (by omega)
  rw [ht, out_parity, hA, hC] at toh
  have hb := h0.2.2.1
  omega

theorem no_six {p0 p1 p2 p3 p4 p5 : Nat}
    (q0 : Prime p0) (q1 : Prime p1) (q2 : Prime p2)
    (q3 : Prime p3) (q4 : Prime p4) (q5 : Prime p5)
    (s0 : Step p0 p1) (s1 : Step p1 p2) (s2 : Step p2 p3)
    (s3 : Step p3 p4) (s4 : Step p4 p5) : False := by
  obtain ⟨m0,a0,b0,c0,h0,e0⟩ := prime_step_odd q0 q1 s0
  obtain ⟨m1,a1,b1,c1,h1,e1⟩ := prime_step_odd q1 q2 s1
  obtain ⟨m2,a2,b2,c2,h2,e2⟩ := prime_step_odd q2 q3 s2
  obtain ⟨m3,a3,b3,c3,h3,e3⟩ := prime_step_odd q3 q4 s3
  obtain ⟨m4,a4,b4,c4,h4,e4⟩ := prime_step_odd q4 q5 s4
  have hm1 : m0 = m1 := same_size h0 (e0 ▸ h1)
  subst m1
  have hm2 : m0 = m2 := same_size h1 (e1 ▸ h2)
  subst m2
  have hm3 : m0 = m3 := same_size h2 (e2 ▸ h3)
  subst m3
  have hm4 : m0 = m4 := same_size h3 (e3 ▸ h4)
  subst m4
  obtain ⟨five0, carry0⟩ := two_step_high h0 e0 h1 e1 q2
  obtain ⟨five1, carry1⟩ := two_step_high h1 e1 h2 e2 q3
  obtain ⟨five2, carry2⟩ := two_step_high h2 e2 h3 e3 q4
  obtain ⟨five3, carry3⟩ := two_step_high h3 e3 h4 e4 q5
  have hB0 := h0.2.2.1
  omega


/-- Every positive natural number has a band between adjacent powers of ten. -/
theorem has_decimal_band {n : Nat} (hn : 0 < n) :
    ∃ m : Nat, 10^m ≤ n ∧ n < 10^(m+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases nz : n = 0
      · subst n
        exact ⟨0, by decide, by decide⟩
      · obtain ⟨m,hlo,hhi⟩ := ih (by omega)
        by_cases h : n+1 < 10^(m+1)
        · exact ⟨m, by omega, h⟩
        · have he : n+1=10^(m+1) := by omega
          refine ⟨m+1, by omega, ?_⟩
          rw [he]
          apply Nat.pow_lt_pow_right (by decide)
          omega

theorem even_power (m : Nat) : 10^m * Rad m = 10^(2*m+1) := by
  unfold Rad
  rw [← Nat.pow_add]
  congr 1
  omega

/-- The block-based relation defines a rotate-and-add successor on every positive number. -/
theorem step_total {n : Nat} (hn : 0 < n) : ∃ s, Step n s := by
  obtain ⟨k,hlo,hhi⟩ := has_decimal_band hn
  by_cases hk : k = 0
  · subst k
    exact ⟨2*n, Step.single n hhi⟩
  by_cases even : k % 2 = 0
  · let m := (k-2)/2
    have he : k = 2*m+2 := by unfold m; omega
    let d := Rad m
    have hd : 0 < d := rad_pos m
    let a := n / d / 10
    let b := (n / d) % 10
    let c := n % d
    have hA : 10^m ≤ a := by
      rw [he, ← square_rad] at hlo
      change 10^m ≤ n / d / 10
      apply (Nat.le_div_iff_mul_le (by decide : 0<10)).2
      apply (Nat.le_div_iff_mul_le hd).2
      rw [Nat.mul_comm (10^m) 10, ← rad_eq]
      exact hlo
    have hA' : a < d := by
      rw [he, show 2*m+2+1 = 2*m+3 by omega, ← ten_square_rad] at hhi
      change n / d / 10 < d
      apply (Nat.div_lt_iff_lt_mul (by decide : 0<10)).2
      apply (Nat.div_lt_iff_lt_mul hd).2
      rw [Nat.mul_comm d 10]
      exact hhi
    have hB : b < 10 := Nat.mod_lt _ (by decide)
    have hC : c < d := Nat.mod_lt _ hd
    have hN : n = Pack d a b c := by
      have h1 : 10*a+b=n/d := by
        have h := Nat.mod_add_div (n/d) 10
        change b+10*a=n/d at h
        omega
      simp only [Pack, h1]
      have h := Nat.div_add_mod' n d
      change (n/d)*d+c = n at h
      exact h.symm
    exact ⟨_, Step.odd m n a b c ⟨hA,hA',hB,hC,hN⟩⟩
  · let m := k/2
    have he : k=2*m+1 := by unfold m; omega
    let d := Rad m
    have hd : 0 < d := rad_pos m
    let a := n/d
    let c := n%d
    have hA : 10^m ≤ a := by
      apply (Nat.le_div_iff_mul_le hd).2
      rw [even_power, ← he]
      exact hlo
    have hA' : a < d := by
      apply (Nat.div_lt_iff_lt_mul hd).2
      rw [square_rad, show 2*m+2 = (2*m+1)+1 by omega, ← he]
      exact hhi
    have hC : c < d := Nat.mod_lt _ hd
    have hN : n = a*d+c := (Nat.div_add_mod' n d).symm
    exact ⟨_, hN ▸ Step.even m a c hA hA' hC⟩

/-- In the even-width case the stated formula is the input plus the swapped blocks. -/
theorem even_swap (d a c : Nat) :
    (d+1)*(a+c) = (a*d+c) + (c*d+a) := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
  rw [Nat.mul_comm d a, Nat.mul_comm d c]
  omega


def DecResult (n k : Nat) : Nat :=
  if k = 0 then 2*n
  else if k % 2 = 0 then
    let d := Rad ((k-2)/2)
    Out d (n/d/10) (n/d%10) (n%d)
  else
    let d := Rad (k/2)
    (d+1)*(n/d+n%d)

theorem decimal_band_unique {n i j : Nat} (hi0 : 10^i ≤ n) (hi1 : n < 10^(i+1))
    (hj0 : 10^j ≤ n) (hj1 : n < 10^(j+1)) : i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · have hp := Nat.pow_le_pow_right (n := 10) (by decide) (show i+1≤j by omega)
    omega
  · exact h
  · have hp := Nat.pow_le_pow_right (n := 10) (by decide) (show j+1≤i by omega)
    omega

theorem step_graph {n s : Nat} (hn : 0 < n) (hs : Step n s) :
    ∃ k : Nat, 10^k ≤ n ∧ n < 10^(k+1) ∧ s = DecResult n k := by
  cases hs with
  | single n h =>
      exact ⟨0, hn, h, by simp [DecResult]⟩
  | even m a c hA hA' hC =>
      let d := Rad m
      have hd : 0 < d := rad_pos m
      refine ⟨2*m+1, ?_, ?_, ?_⟩
      · rw [← even_power]
        have h := Nat.mul_le_mul_right d hA
        change 10^m*d ≤ a*d at h
        change 10^m*d ≤ a*d+c
        omega
      · rw [show 2*m+1+1=2*m+2 by omega, ← square_rad]
        have h := Nat.mul_le_mul_right d (show a+1≤d from hA')
        rw [Nat.add_mul, Nat.one_mul] at h
        change a*d+d≤d*d at h
        change a*d+c<d*d
        omega
      · have hD : (a*d+c)/d=a := by
          rw [Nat.mul_comm a, Nat.mul_add_div hd, Nat.div_eq_of_lt hC, Nat.add_zero]
        have hM : (a*d+c)%d=c := Nat.mul_add_mod_of_lt hC
        have hno : 2*m+1≠0 := by omega
        have hpar : (2*m+1)%2≠0 := by omega
        have hhalf : (2*m+1)/2=m := by omega
        simp only [DecResult, hno, if_false, hpar, hhalf]
        change (d+1)*(a+c)=(d+1)*((a*d+c)/d+(a*d+c)%d)
        rw [hD,hM]
  | odd m n a b c h =>
      refine ⟨2*m+2, ?_, ?_, ?_⟩
      · rw [← square_rad]
        exact pack_lower h
      · rw [show 2*m+2+1=2*m+3 by omega, ← ten_square_rad]
        exact blocks_upper h
      · let d := Rad m
        have hd : 0<d := rad_pos m
        have hD : n/d=10*a+b := by
          rw [h.2.2.2.2]
          unfold Pack
          rw [Nat.mul_comm (10*a+b) d, Nat.mul_add_div hd,
            Nat.div_eq_of_lt h.2.2.2.1, Nat.add_zero]
        have hM : n%d=c := by
          rw [h.2.2.2.2]
          exact Nat.mul_add_mod_of_lt h.2.2.2.1
        have hno : 2*m+2≠0 := by omega
        have hpar : (2*m+2)%2=0 := by omega
        have hhalf : (2*m+2-2)/2=m := by omega
        simp only [DecResult,hno,if_false,hpar,if_true,hhalf]
        change Out d a b c = Out d (n/d/10) (n/d%10) (n%d)
        have hB := h.2.2.1
        have left : (10*a+b)/10=a := by omega
        have mid : (10*a+b)%10=b := by omega
        rw [hD,hM,left,mid]

/-- The relational formulation is exactly a single-valued operation for positive inputs. -/
theorem step_unique {n s t : Nat} (hn : 0 < n) (hs : Step n s) (ht : Step n t) :
    s = t := by
  obtain ⟨i,hi,hi',eqi⟩ := step_graph hn hs
  obtain ⟨j,hj,hj',eqj⟩ := step_graph hn ht
  have he := decimal_band_unique hi hi' hj hj'
  rw [eqi,eqj,he]

theorem prime_trial {n r : Nat} (hn : 2 ≤ n) (limit : n < (r+1)*(r+1))
    (trial : ∀ d : Nat, 2 ≤ d → d ≤ r → n % d ≠ 0) : Prime n := by
  refine ⟨hn, ?_⟩
  intro a b hab
  by_cases ha : a = 1
  · exact Or.inl ha
  by_cases hb : b = 1
  · exact Or.inr hb
  have hap : 2 ≤ a := by
    by_cases hz : a = 0
    · simp [hz] at hab
      omega
    · omega
  have hbp : 2 ≤ b := by
    by_cases hz : b = 0
    · simp [hz] at hab
      omega
    · omega
  have small : a ≤ r ∨ b ≤ r := by
    by_cases h1 : a ≤ r
    · exact Or.inl h1
    · by_cases h2 : b ≤ r
      · exact Or.inr h2
      · have hmul := Nat.mul_le_mul (show r+1≤a by omega) (show r+1≤b by omega)
        omega
  exfalso
  rcases small with h | h
  · exact (trial a hap h) (by rw [hab]; exact Nat.mul_mod_right a b)
  · exact (trial b hbp h) (by rw [hab]; exact Nat.mul_mod_left a b)


/-- Trial division by the residue classes −1 and +1 mod 6, starting with 5 and 7.
    Separate small tests limit the kernel's live reduction memory. -/
def testSix (n lo : Nat) : Nat → Bool
  | 0 => true
  | count+1 => ((n%(6*lo+5) != 0) && (n%(6*lo+7) != 0)) &&
      testSix n (lo+1) count

theorem testSix_split {n lo count : Nat} (h : testSix n lo (count+1) = true) :
    ((n%(6*lo+5) != 0) = true ∧ (n%(6*lo+7) != 0) = true) ∧
    testSix n (lo+1) count = true := by
  simpa only [testSix, Bool.and_eq_true] using h

theorem testSix_sound {n lo count : Nat} (h : testSix n lo count = true)
    {i : Nat} (hlo : lo ≤ i) (hhi : i < lo+count) :
    n%(6*i+5) ≠ 0 ∧ n%(6*i+7) ≠ 0 := by
  induction count generalizing lo with
  | zero => omega
  | succ c ih =>
    have raw := testSix_split h
    by_cases he : i=lo
    · subst i
      simpa using raw.1
    · exact ih raw.2 (by omega) (by omega)

theorem testSix_append {n lo c0 c1 : Nat}
    (h0 : testSix n lo c0 = true) (h1 : testSix n (lo+c0) c1 = true) :
    testSix n lo (c0+c1) = true := by
  induction c0 generalizing lo with
  | zero => simpa only [Nat.add_zero, Nat.zero_add] using h1
  | succ c ih =>
    obtain ⟨first,rest⟩ := testSix_split h0
    have hs : testSix n (lo+1+c) c1 = true := by
      rw [show lo+1+c=lo+(c+1) by omega]
      exact h1
    have htail := ih rest hs
    rw [show c+1+c1=c+c1+1 by omega]
    simp only [testSix, Bool.and_eq_true]
    exact ⟨first,htail⟩

theorem certified_prime_six {n count : Nat} (hn : 2 ≤ n)
    (limit : n < (6*count+2)*(6*count+2)) (two : n%2 ≠ 0) (three : n%3 ≠ 0)
    (check : testSix n 0 count = true) : Prime n := by
  apply prime_trial (r := 6*count+1) hn limit
  intro d hmin hmax hzero
  have dn : d ∣ n := Nat.dvd_of_mod_eq_zero hzero
  have r2 : d%2 ≠ 0 := by
    intro h2
    exact two (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h2) dn))
  have r3 : d%3 ≠ 0 := by
    intro h3
    exact three (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h3) dn))
  have hs : d%6=1 ∨ d%6=5 := by omega
  rcases hs with h | h
  · let i := (d-7)/6
    have hEq : d=6*i+7 := by unfold i; omega
    have hi : i<count := by omega
    exact ((testSix_sound check (i := i) (Nat.zero_le i) (by simpa only [Nat.zero_add] using hi)).2)
      (hEq ▸ hzero)
  · let i := (d-5)/6
    have hEq : d=6*i+5 := by unfold i; omega
    have hi : i<count := by omega
    exact ((testSix_sound check (i := i) (Nat.zero_le i) (by simpa only [Nat.zero_add] using hi)).1)
      (hEq ▸ hzero)


/-- An opaque wrapper keeps composition from unfolding any numeric trial reduction. -/
structure SixCert (n lo count : Nat) : Prop where
  verified : testSix n lo count = true

theorem sixCertAppend {n lo c0 c1 : Nat}
    (h0 : SixCert n lo c0) (h1 : SixCert n (lo+c0) c1) :
    SixCert n lo (c0+c1) := ⟨testSix_append h0.verified h1.verified⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p0c0 : SixCert 10010905789 0 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p0c1 : SixCert 10010905789 2048 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p0c2 : SixCert 10010905789 4096 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p0c3 : SixCert 10010905789 6144 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p0c4 : SixCert 10010905789 8192 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p0c5 : SixCert 10010905789 10240 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p0c6 : SixCert 10010905789 12288 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p0c7 : SixCert 10010905789 14336 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p0c8 : SixCert 10010905789 16384 292 := ⟨by decide +kernel⟩

private theorem p0all : SixCert 10010905789 0 16676 :=
  (@sixCertAppend 10010905789 0 8192 8484 (@sixCertAppend 10010905789 0 4096 4096 (@sixCertAppend 10010905789 0 2048 2048 p0c0 p0c1) (@sixCertAppend 10010905789 4096 2048 2048 p0c2 p0c3)) (@sixCertAppend 10010905789 8192 4096 4388 (@sixCertAppend 10010905789 8192 2048 2048 p0c4 p0c5) (@sixCertAppend 10010905789 12288 2048 2340 p0c6 (@sixCertAppend 10010905789 14336 2048 292 p0c7 p0c8))))

theorem p0cert : Prime 10010905789 := by
  exact certified_prime_six (count := 16676) (by decide) (by decide) (by decide) (by decide) p0all.verified

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p1c0 : SixCert 15800815799 0 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p1c1 : SixCert 15800815799 2048 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p1c2 : SixCert 15800815799 4096 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p1c3 : SixCert 15800815799 6144 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p1c4 : SixCert 15800815799 8192 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p1c5 : SixCert 15800815799 10240 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p1c6 : SixCert 15800815799 12288 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p1c7 : SixCert 15800815799 14336 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p1c8 : SixCert 15800815799 16384 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p1c9 : SixCert 15800815799 18432 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p1c10 : SixCert 15800815799 20480 470 := ⟨by decide +kernel⟩

private theorem p1all : SixCert 15800815799 0 20950 :=
  (@sixCertAppend 15800815799 0 10240 10710 (@sixCertAppend 15800815799 0 4096 6144 (@sixCertAppend 15800815799 0 2048 2048 p1c0 p1c1) (@sixCertAppend 15800815799 4096 2048 4096 p1c2 (@sixCertAppend 15800815799 6144 2048 2048 p1c3 p1c4))) (@sixCertAppend 15800815799 10240 6144 4566 (@sixCertAppend 15800815799 10240 2048 4096 p1c5 (@sixCertAppend 15800815799 12288 2048 2048 p1c6 p1c7)) (@sixCertAppend 15800815799 16384 2048 2518 p1c8 (@sixCertAppend 15800815799 18432 2048 470 p1c9 p1c10))))

theorem p1cert : Prime 15800815799 := by
  exact certified_prime_six (count := 20950) (by decide) (by decide) (by decide) (by decide) p1all.verified

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p2c0 : SixCert 31600631599 0 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p2c1 : SixCert 31600631599 2048 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p2c2 : SixCert 31600631599 4096 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p2c3 : SixCert 31600631599 6144 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p2c4 : SixCert 31600631599 8192 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p2c5 : SixCert 31600631599 10240 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p2c6 : SixCert 31600631599 12288 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p2c7 : SixCert 31600631599 14336 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p2c8 : SixCert 31600631599 16384 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p2c9 : SixCert 31600631599 18432 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p2c10 : SixCert 31600631599 20480 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p2c11 : SixCert 31600631599 22528 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p2c12 : SixCert 31600631599 24576 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p2c13 : SixCert 31600631599 26624 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p2c14 : SixCert 31600631599 28672 956 := ⟨by decide +kernel⟩

private theorem p2all : SixCert 31600631599 0 29628 :=
  (@sixCertAppend 31600631599 0 14336 15292 (@sixCertAppend 31600631599 0 6144 8192 (@sixCertAppend 31600631599 0 2048 4096 p2c0 (@sixCertAppend 31600631599 2048 2048 2048 p2c1 p2c2)) (@sixCertAppend 31600631599 6144 4096 4096 (@sixCertAppend 31600631599 6144 2048 2048 p2c3 p2c4) (@sixCertAppend 31600631599 10240 2048 2048 p2c5 p2c6))) (@sixCertAppend 31600631599 14336 8192 7100 (@sixCertAppend 31600631599 14336 4096 4096 (@sixCertAppend 31600631599 14336 2048 2048 p2c7 p2c8) (@sixCertAppend 31600631599 18432 2048 2048 p2c9 p2c10)) (@sixCertAppend 31600631599 22528 4096 3004 (@sixCertAppend 31600631599 22528 2048 2048 p2c11 p2c12) (@sixCertAppend 31600631599 26624 2048 956 p2c13 p2c14))))

theorem p2cert : Prime 31600631599 := by
  exact certified_prime_six (count := 29628) (by decide) (by decide) (by decide) (by decide) p2all.verified

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p3c0 : SixCert 63200263199 0 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p3c1 : SixCert 63200263199 2048 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p3c2 : SixCert 63200263199 4096 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p3c3 : SixCert 63200263199 6144 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p3c4 : SixCert 63200263199 8192 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p3c5 : SixCert 63200263199 10240 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p3c6 : SixCert 63200263199 12288 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p3c7 : SixCert 63200263199 14336 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p3c8 : SixCert 63200263199 16384 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p3c9 : SixCert 63200263199 18432 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p3c10 : SixCert 63200263199 20480 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p3c11 : SixCert 63200263199 22528 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p3c12 : SixCert 63200263199 24576 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p3c13 : SixCert 63200263199 26624 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p3c14 : SixCert 63200263199 28672 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p3c15 : SixCert 63200263199 30720 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p3c16 : SixCert 63200263199 32768 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p3c17 : SixCert 63200263199 34816 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p3c18 : SixCert 63200263199 36864 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p3c19 : SixCert 63200263199 38912 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p3c20 : SixCert 63200263199 40960 940 := ⟨by decide +kernel⟩

private theorem p3all : SixCert 63200263199 0 41900 :=
  (@sixCertAppend 63200263199 0 20480 21420 (@sixCertAppend 63200263199 0 10240 10240 (@sixCertAppend 63200263199 0 4096 6144 (@sixCertAppend 63200263199 0 2048 2048 p3c0 p3c1) (@sixCertAppend 63200263199 4096 2048 4096 p3c2 (@sixCertAppend 63200263199 6144 2048 2048 p3c3 p3c4))) (@sixCertAppend 63200263199 10240 4096 6144 (@sixCertAppend 63200263199 10240 2048 2048 p3c5 p3c6) (@sixCertAppend 63200263199 14336 2048 4096 p3c7 (@sixCertAppend 63200263199 16384 2048 2048 p3c8 p3c9)))) (@sixCertAppend 63200263199 20480 10240 11180 (@sixCertAppend 63200263199 20480 4096 6144 (@sixCertAppend 63200263199 20480 2048 2048 p3c10 p3c11) (@sixCertAppend 63200263199 24576 2048 4096 p3c12 (@sixCertAppend 63200263199 26624 2048 2048 p3c13 p3c14))) (@sixCertAppend 63200263199 30720 6144 5036 (@sixCertAppend 63200263199 30720 2048 4096 p3c15 (@sixCertAppend 63200263199 32768 2048 2048 p3c16 p3c17)) (@sixCertAppend 63200263199 36864 2048 2988 p3c18 (@sixCertAppend 63200263199 38912 2048 940 p3c19 p3c20)))))

theorem p3cert : Prime 63200263199 := by
  exact certified_prime_six (count := 41900) (by decide) (by decide) (by decide) (by decide) p3all.verified

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p4c0 : SixCert 126399526399 0 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p4c1 : SixCert 126399526399 2048 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p4c2 : SixCert 126399526399 4096 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p4c3 : SixCert 126399526399 6144 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p4c4 : SixCert 126399526399 8192 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p4c5 : SixCert 126399526399 10240 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p4c6 : SixCert 126399526399 12288 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p4c7 : SixCert 126399526399 14336 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p4c8 : SixCert 126399526399 16384 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p4c9 : SixCert 126399526399 18432 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p4c10 : SixCert 126399526399 20480 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p4c11 : SixCert 126399526399 22528 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p4c12 : SixCert 126399526399 24576 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p4c13 : SixCert 126399526399 26624 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p4c14 : SixCert 126399526399 28672 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p4c15 : SixCert 126399526399 30720 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p4c16 : SixCert 126399526399 32768 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p4c17 : SixCert 126399526399 34816 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p4c18 : SixCert 126399526399 36864 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p4c19 : SixCert 126399526399 38912 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p4c20 : SixCert 126399526399 40960 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p4c21 : SixCert 126399526399 43008 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p4c22 : SixCert 126399526399 45056 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p4c23 : SixCert 126399526399 47104 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p4c24 : SixCert 126399526399 49152 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p4c25 : SixCert 126399526399 51200 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p4c26 : SixCert 126399526399 53248 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p4c27 : SixCert 126399526399 55296 2048 := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem p4c28 : SixCert 126399526399 57344 1911 := ⟨by decide +kernel⟩

private theorem p4all : SixCert 126399526399 0 59255 :=
  (@sixCertAppend 126399526399 0 28672 30583 (@sixCertAppend 126399526399 0 14336 14336 (@sixCertAppend 126399526399 0 6144 8192 (@sixCertAppend 126399526399 0 2048 4096 p4c0 (@sixCertAppend 126399526399 2048 2048 2048 p4c1 p4c2)) (@sixCertAppend 126399526399 6144 4096 4096 (@sixCertAppend 126399526399 6144 2048 2048 p4c3 p4c4) (@sixCertAppend 126399526399 10240 2048 2048 p4c5 p4c6))) (@sixCertAppend 126399526399 14336 6144 8192 (@sixCertAppend 126399526399 14336 2048 4096 p4c7 (@sixCertAppend 126399526399 16384 2048 2048 p4c8 p4c9)) (@sixCertAppend 126399526399 20480 4096 4096 (@sixCertAppend 126399526399 20480 2048 2048 p4c10 p4c11) (@sixCertAppend 126399526399 24576 2048 2048 p4c12 p4c13)))) (@sixCertAppend 126399526399 28672 14336 16247 (@sixCertAppend 126399526399 28672 6144 8192 (@sixCertAppend 126399526399 28672 2048 4096 p4c14 (@sixCertAppend 126399526399 30720 2048 2048 p4c15 p4c16)) (@sixCertAppend 126399526399 34816 4096 4096 (@sixCertAppend 126399526399 34816 2048 2048 p4c17 p4c18) (@sixCertAppend 126399526399 38912 2048 2048 p4c19 p4c20))) (@sixCertAppend 126399526399 43008 8192 8055 (@sixCertAppend 126399526399 43008 4096 4096 (@sixCertAppend 126399526399 43008 2048 2048 p4c21 p4c22) (@sixCertAppend 126399526399 47104 2048 2048 p4c23 p4c24)) (@sixCertAppend 126399526399 51200 4096 3959 (@sixCertAppend 126399526399 51200 2048 2048 p4c25 p4c26) (@sixCertAppend 126399526399 55296 2048 1911 p4c27 p4c28)))))

theorem p4cert : Prime 126399526399 := by
  exact certified_prime_six (count := 59255) (by decide) (by decide) (by decide) (by decide) p4all.verified

theorem example01 : Step 10010905789 15800815799 :=
  Step.odd 4 10010905789 10010 9 5789 (by unfold Blocks; decide)
theorem example12 : Step 15800815799 31600631599 :=
  Step.odd 4 15800815799 15800 8 15799 (by unfold Blocks; decide)
theorem example23 : Step 31600631599 63200263199 :=
  Step.odd 4 31600631599 31600 6 31599 (by unfold Blocks; decide)
theorem example34 : Step 63200263199 126399526399 :=
  Step.odd 4 63200263199 63200 2 63199 (by unfold Blocks; decide)

theorem sharp : ∃ p0 p1 p2 p3 p4 : Nat,
    Prime p0 ∧ Prime p1 ∧ Prime p2 ∧ Prime p3 ∧ Prime p4 ∧
    Step p0 p1 ∧ Step p1 p2 ∧ Step p2 p3 ∧ Step p3 p4 :=
  ⟨10010905789, 15800815799, 31600631599, 63200263199, 126399526399,
    p0cert, p1cert, p2cert, p3cert, p4cert,
    example01, example12, example23, example34⟩

theorem article :
    (∀ p0 p1 p2 p3 p4 p5 : Nat,
      Prime p0 → Prime p1 → Prime p2 → Prime p3 → Prime p4 → Prime p5 →
      Step p0 p1 → Step p1 p2 → Step p2 p3 → Step p3 p4 → Step p4 p5 → False) ∧
    (∃ p0 p1 p2 p3 p4 : Nat,
      Prime p0 ∧ Prime p1 ∧ Prime p2 ∧ Prime p3 ∧ Prime p4 ∧
      Step p0 p1 ∧ Step p1 p2 ∧ Step p2 p3 ∧ Step p3 p4) :=
  ⟨fun _ _ _ _ _ _ => no_six, sharp⟩

#print axioms A086004.step_total
#print axioms A086004.step_unique
#print axioms A086004.no_six
#print axioms A086004.sharp
#print axioms A086004.article

end A086004

