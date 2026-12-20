import Lean

/-! A165300: exact greedy alternating decimal words. -/
namespace A165300

inductive Start where
  | one
  | two
  deriving DecidableEq

def flip : Start → Start
  | .one => .two
  | .two => .one

def digit : Start → Nat
  | .one => 1
  | .two => 2

def nextDigit (s : Start) (l : Nat) : Nat :=
  digit (if l % 2 = 0 then s else flip s)

/-- The alternating decimal word, with 0 used only for the empty word. -/
def word (s : Start) : Nat → Nat
  | 0 => 0
  | n+1 => 10 * word s n + nextDigit s n

theorem word_add_one (s : Start) (n : Nat) :
    word s (n+1) = 10 * word s n + nextDigit s n := rfl

theorem flip_twice (s : Start) : flip (flip s) = s := by cases s <;> rfl

theorem nextDigit_pos (s : Start) (n : Nat) : 0 < nextDigit s n := by
  unfold nextDigit
  split <;> rename_i h <;> cases s <;> decide

theorem nextDigit_le (s : Start) (n : Nat) : nextDigit s n ≤ 2 := by
  unfold nextDigit
  split <;> rename_i h <;> cases s <;> decide

theorem word_succ_lt (s : Start) (n : Nat) : word s n < word s (n+1) := by
  rw [word]
  have h := nextDigit_pos s n
  omega

theorem word_le_of_le (s : Start) {a b : Nat} (h : a ≤ b) : word s a ≤ word s b := by
  induction b with
  | zero =>
    have he : a = 0 := by omega
    simp [he]
  | succ b ih =>
    by_cases he : a = b + 1
    · simp [he]
    · have hab : a ≤ b := by omega
      have hh := ih hab
      have hs := word_succ_lt s b
      omega

theorem word_lt_of_lt (s : Start) {a b : Nat} (h : a < b) : word s a < word s b := by
  have h1 := word_succ_lt s a
  have h2 := word_le_of_le s (show a + 1 ≤ b by omega)
  omega

theorem one_lt_two (n : Nat) : word .one (n+1) < word .two (n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [word_add_one .one (n+1), word_add_one .two (n+1)]
    have h1 := nextDigit_le .one (n+1)
    have h2 := nextDigit_pos .two (n+1)
    omega

theorem two_le_twice_one (n : Nat) : word .two n ≤ 2 * word .one n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [word_add_one .one n, word_add_one .two n]
    have h1 := nextDigit_pos .one n
    have h2 := nextDigit_le .two n
    omega

theorem shorter_lt (s t : Start) {n m : Nat} (h : n < m) : word s n < word t m := by
  have h1 : word s n ≤ 2 * word .one n := by
    cases s
    · omega
    · exact two_le_twice_one n
  have h2 : 2 * word .one n < word .one (n+1) := by
    rw [word]
    have hp := nextDigit_pos .one n
    omega
  have h3 := word_le_of_le .one (show n+1 ≤ m by omega)
  have h4 : word .one m ≤ word t m := by
    cases t
    · exact Nat.le_refl _
    · cases m with
      | zero => decide
      | succ j => exact Nat.le_of_lt (one_lt_two j)
  omega

theorem word_injective {s t : Start} {n m : Nat} (hn : 0 < n)
    (h : word s n = word t m) : s = t ∧ n = m := by
  have hnm : n = m := by
    rcases Nat.lt_trichotomy n m with hlt | he | hgt
    · have hh := shorter_lt s t hlt
      omega
    · exact he
    · have hh := shorter_lt t s hgt
      omega
  subst m
  constructor
  · by_cases he : s = t
    · exact he
    · cases n with
      | zero => omega
      | succ n =>
        cases s <;> cases t
        · exact rfl
        · have hh := one_lt_two n
          omega
        · have hh := one_lt_two n
          omega
        · exact rfl
  · rfl

theorem nextDigit_flip (s : Start) (n : Nat) :
    nextDigit s (n+1) = nextDigit (flip s) n := by
  have hc : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hc with h | h
  · have hs : (n+1)%2 ≠ 0 := by omega
    simp [nextDigit, h, hs]
  · have hs : (n+1)%2 = 0 := by omega
    have hn : n%2 ≠ 0 := by omega
    simp [nextDigit, hs, hn, flip_twice]

theorem prepend_word (s : Start) (n : Nat) :
    word s (n+1) = digit s * 10^n + word (flip s) n := by
  induction n with
  | zero => cases s <;> decide
  | succ n ih =>
    rw [word_add_one s (n+1), ih, word_add_one (flip s) n, nextDigit_flip, Nat.pow_succ]
    cases s <;> simp only [digit] <;> omega

structure State where
  next : Start
  len1 : Nat
  len2 : Nat

def cut (s : State) : Start → Nat
  | .one => s.len1
  | .two => s.len2

def Healthy (s : State) : Prop := ∀ t : Start, 0 < cut s t

def step (s : State) : State :=
  let l := cut s s.next
  let next := if l % 2 = 0 then s.next else flip s.next
  match s.next with
  | .one => ⟨next, s.len1+1, s.len2⟩
  | .two => ⟨next, s.len1, s.len2+1⟩

def emitted (s : State) : Nat := word s.next (cut s s.next)

def Admissible (t : Start) (x : Nat) : Prop := ∃ l : Nat, 0 < l ∧ word t l = x

def Used (s : State) (x : Nat) : Prop :=
  ∃ t : Start, ∃ l : Nat, 0 < l ∧ l < cut s t ∧ word t l = x

theorem cut_step (s : State) (t : Start) :
    cut (step s) t = cut s t + (if t = s.next then 1 else 0) := by
  rcases s with ⟨next,l1,l2⟩
  cases next <;> cases t <;> simp [step, cut]

theorem step_healthy {s : State} (hs : Healthy s) : Healthy (step s) := by
  intro t
  rw [cut_step]
  have hp := hs t
  omega

theorem emitted_greedy {s : State} (hs : Healthy s) :
    Admissible s.next (emitted s) ∧ ¬ Used s (emitted s) ∧
    (∀ y : Nat, Admissible s.next y → ¬ Used s y → emitted s ≤ y) := by
  refine ⟨⟨cut s s.next, hs _, rfl⟩, ?_, ?_⟩
  · rintro ⟨t,l,hl,hlcut,he⟩
    have hi := word_injective hl he
    rcases hi with ⟨ht,hi⟩
    rw [ht, hi] at hlcut
    omega
  · rintro y ⟨l,hl,hy⟩ hn
    have hc : cut s s.next ≤ l := by
      by_cases he : cut s s.next ≤ l
      · exact he
      · exact False.elim (hn ⟨s.next,l,hl,by omega,hy⟩)
    rw [← hy]
    exact word_le_of_le s.next hc

theorem used_step {s : State} (hs : Healthy s) (x : Nat) :
    Used (step s) x ↔ Used s x ∨ x = emitted s := by
  constructor
  · rintro ⟨t,l,hl,hlcut,he⟩
    rw [cut_step] at hlcut
    by_cases ht : t = s.next
    · simp [ht] at hlcut
      by_cases hlt : l < cut s s.next
      · exact Or.inl ⟨t,l,hl,by simpa [ht] using hlt,he⟩
      · have hl' : l = cut s s.next := by omega
        apply Or.inr
        simp [ht, hl'] at he
        exact he.symm
    · simp [ht] at hlcut
      exact Or.inl ⟨t,l,hl,hlcut,he⟩
  · rintro (⟨t,l,hl,hlt,he⟩ | he)
    · refine ⟨t,l,hl,?_,he⟩
      rw [cut_step]
      omega
    · refine ⟨s.next,cut s s.next,hs _,?_,he.symm⟩
      simp [cut_step]

def init : State := ⟨.one,1,1⟩

def run : Nat → State
  | 0 => init
  | n+1 => step (run n)

def term (n : Nat) : Nat := emitted (run n)

theorem run_healthy (n : Nat) : Healthy (run n) := by
  induction n with
  | zero =>
    intro t
    cases t <;> decide
  | succ n ih => exact step_healthy ih

theorem used_run (n x : Nat) : Used (run n) x ↔ ∃ i : Nat, i < n ∧ term i = x := by
  induction n with
  | zero =>
    constructor
    · rintro ⟨t,l,hl,hc,_⟩
      cases t <;> change l < 1 at hc <;> omega
    · rintro ⟨i,hi,_⟩
      omega
  | succ n ih =>
    change Used (step (run n)) x ↔ _
    rw [used_step (run_healthy n), ih]
    constructor
    · rintro (⟨i,hi,he⟩ | he)
      · exact ⟨i,by omega,he⟩
      · exact ⟨n,by omega,he.symm⟩
    · rintro ⟨i,hi,he⟩
      by_cases hh : i < n
      · exact Or.inl ⟨i,hh,he⟩
      · have hie : i = n := by omega
        subst i
        exact Or.inr he.symm

/-- Exact greedy minimality among all compatible unused decimal words. -/
theorem greedy_sequence (n : Nat) :
    Admissible (run n).next (term n) ∧
    (∀ i : Nat, i < n → term i ≠ term n) ∧
    (∀ y : Nat, Admissible (run n).next y →
      (∀ i : Nat, i < n → term i ≠ y) → term n ≤ y) ∧
    (run (n+1)).next =
      (if cut (run n) (run n).next % 2 = 0 then (run n).next else flip (run n).next) := by
  obtain ⟨ha,hn,hm⟩ := emitted_greedy (run_healthy n)
  refine ⟨ha, ?_, ?_, ?_⟩
  · intro i hi he
    exact hn ((used_run n (term n)).2 ⟨i,hi,he⟩)
  · intro y hy hyc
    apply hm y hy
    intro hu
    obtain ⟨i,hi,he⟩ := (used_run n y).1 hu
    exact hyc i hi he
  · change (step (run n)).next = _
    generalize run n = st
    rcases st with ⟨t,l1,l2⟩
    cases t <;> rfl

def C0 (k : Nat) : State := ⟨.one,2*k,2*k⟩
def C1 (k : Nat) : State := ⟨.one,2*k+1,2*k⟩
def C2 (k : Nat) : State := ⟨.two,2*k+2,2*k⟩
def C3 (k : Nat) : State := ⟨.two,2*k+2,2*k+1⟩

theorem C01 (k : Nat) : step (C0 k) = C1 k := by
  have hev : (2*k)%2 = 0 := by omega
  simp [step, C0, C1, cut, hev]

theorem C12 (k : Nat) : step (C1 k) = C2 k := by
  simp [step, C1, C2, cut, flip]

theorem C23 (k : Nat) : step (C2 k) = C3 k := by
  have hev : (2*k)%2 = 0 := by omega
  simp [step, C2, C3, cut, hev]

theorem C30 (k : Nat) : step (C3 k) = C0 (k+1) := by
  have he : 2*k+1+1=2*(k+1) := by omega
  simp [step, C3, C0, cut, flip, he]

theorem block_state (k : Nat) : run (4*k+2) = C0 (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 4*(k+1)+2 = (4*k+2)+1+1+1+1 by omega]
    change step (step (step (step (run (4*k+2))))) = C0 (k+1+1)
    rw [ih, C01, C12, C23, C30]

/-- The OEIS uses positive indices; the auxiliary run is zero-indexed. -/
def a (n : Nat) : Nat := term (n-1)

theorem initial : a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 12 := by decide

theorem block (k : Nat) :
    a (4*k+3) = word .one (2*(k+1)) ∧
    a (4*k+4) = word .one (2*(k+1)+1) ∧
    a (4*k+5) = word .two (2*(k+1)) ∧
    a (4*k+6) = word .two (2*(k+1)+1) := by
  unfold a term emitted
  rw [show 4*k+3-1 = 4*k+2 by omega,
      show 4*k+4-1 = (4*k+2)+1 by omega,
      show 4*k+5-1 = (4*k+2)+1+1 by omega,
      show 4*k+6-1 = (4*k+2)+1+1+1 by omega]
  have h0 := block_state k
  have h1 : run ((4*k+2)+1) = C1 (k+1) := by
    change step (run (4*k+2)) = _
    rw [h0,C01]
  have h2 : run ((4*k+2)+1+1) = C2 (k+1) := by
    change step (run ((4*k+2)+1)) = _
    rw [h1,C12]
  have h3 : run ((4*k+2)+1+1+1) = C3 (k+1) := by
    change step (run ((4*k+2)+1+1)) = _
    rw [h2,C23]
  rw [h0,h1,h2,h3]
  simp [C0,C1,C2,C3,cut]

theorem append_even (s : Start) (k : Nat) :
    word s (2*(k+1)+1) = 10*word s (2*(k+1)) + digit s := by
  have heven : (2*(k+1))%2 = 0 := by omega
  rw [word_add_one]
  simp [nextDigit,heven]

theorem transitions (k : Nat) :
    a (4*k+4) = 10*a (4*k+3)+1 ∧
    a (4*k+4) = 10^(2*(k+1))+a (4*k+5) ∧
    a (4*k+6) = 10*a (4*k+5)+2 ∧
    a (4*k+7) = 10^(2*(k+1)+1)+a (4*k+6) := by
  obtain ⟨h1,h2,h3,h4⟩ := block k
  have h5 := (block (k+1)).1
  rw [show 4*(k+1)+3 = 4*k+7 by omega,
      show 2*(k+1+1) = 2*(k+1)+1+1 by omega] at h5
  rw [h1,h2,h3,h4,h5]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact append_even .one k
  · simpa [digit,flip] using prepend_word .one (2*(k+1))
  · exact append_even .two k
  · simpa [digit,flip] using prepend_word .one (2*(k+1)+1)

theorem boundaryTransition : a 3 = 10 + a 2 := by decide

/-- The block theorem using the paper's positive block index. -/
theorem block_paper (k : Nat) (hk : 1 ≤ k) :
    a (4*k-1) = word .one (2*k) ∧
    a (4*k) = word .one (2*k+1) ∧
    a (4*k+1) = word .two (2*k) ∧
    a (4*k+2) = word .two (2*k+1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [show 4*(m+1)-1 = 4*m+3 by omega]
  exact block m

/-- The recurrence represents a genuine decimal word, with no leading zero. -/
theorem word_decimal_length (s : Start) (n : Nat) :
    10^n ≤ word s (n+1) ∧ word s (n+1) < 10^(n+1) := by
  have upper (s : Start) (j : Nat) : word s j < 10^j := by
    induction j with
    | zero => simp [word]
    | succ j ih =>
      rw [word_add_one, Nat.pow_succ]
      have hh := nextDigit_le s j
      omega
  refine ⟨?_,upper s (n+1)⟩
  rw [prepend_word]
  cases s <;> simp only [digit] <;> omega

/-- Number of digits emitted strictly before the zero-indexed step n. -/
def digitsBefore : Nat → Nat
  | 0 => 0
  | n+1 => digitsBefore n + cut (run n) (run n).next

/-- At every step the required first symbol is the actual next digit of 1212... . -/
theorem stream_alignment (n : Nat) :
    (run n).next = (if digitsBefore n % 2 = 0 then Start.one else Start.two) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [(greedy_sequence n).2.2.2]
    rw [digitsBefore]
    have hl : cut (run n) (run n).next % 2 = 0 ∨
        cut (run n) (run n).next % 2 = 1 := by omega
    have hd : digitsBefore n % 2 = 0 ∨ digitsBefore n % 2 = 1 := by omega
    rcases hd with h0 | h1 <;> rcases hl with h2 | h3
    · have hsum : (digitsBefore n + cut (run n) (run n).next) % 2 = 0 := by omega
      rw [if_pos h2, if_pos hsum]
      simpa [h0] using ih
    · have hsum : (digitsBefore n + cut (run n) (run n).next) % 2 ≠ 0 := by omega
      have hne : cut (run n) (run n).next % 2 ≠ 0 := by omega
      rw [if_neg hne, if_neg hsum]
      have ht : (run n).next = Start.one := by simpa [h0] using ih
      rw [ht]
      rfl
    · have hsum : (digitsBefore n + cut (run n) (run n).next) % 2 ≠ 0 := by omega
      have hne : digitsBefore n % 2 ≠ 0 := by omega
      rw [if_pos h2, if_neg hsum]
      simpa [hne] using ih
    · have hsum : (digitsBefore n + cut (run n) (run n).next) % 2 = 0 := by omega
      have hne : cut (run n) (run n).next % 2 ≠ 0 := by omega
      have hne' : digitsBefore n % 2 ≠ 0 := by omega
      rw [if_neg hne, if_pos hsum]
      have ht : (run n).next = Start.two := by simpa [hne'] using ih
      rw [ht]
      rfl

#print axioms word_decimal_length
#print axioms stream_alignment
#print axioms greedy_sequence
#print axioms block_paper
#print axioms transitions
#print axioms boundaryTransition

end A165300
