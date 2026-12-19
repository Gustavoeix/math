import Lean

namespace A384890
/-- The adjacent-ones count obtained by dropping the final binary digit. -/
def g (n : Nat) : Nat :=
  if n < 2 then 0 else g (n / 2) + (if n % 4 = 3 then 1 else 0)
termination_by n
decreasing_by omega

def a (n : Nat) : Nat := if n = 0 then 0 else g n + 1

theorem even (m : Nat) : g (2 * m) = g m := by
  cases m with
  | zero => rfl
  | succ m =>
    rw [g]
    have h : ¬ 2 * (m+1) < 2 := by omega
    have h' : (2 * (m+1)) / 2 = m+1 := by omega
    have h'' : ¬ (2 * (m+1)) % 4 = 3 := by omega
    simp [h,h',h'']

theorem odd (m : Nat) : g (2 * m + 1) = g m + m % 2 := by
  cases m with
  | zero => simp [g]
  | succ m =>
    rw [g]
    have h : ¬ 2 * (m+1) + 1 < 2 := by omega
    have h' : (2 * (m+1) + 1) / 2 = m+1 := by omega
    simp only [h, if_false, h']
    split <;> omega

theorem increment (n : Nat) : g (n+1) ≤ g n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    let m := n/2
    by_cases h : n % 2 = 0
    · have h1 : n = 2*m := by dsimp [m]; omega
      rw [h1, even, odd]
      omega
    · have h1 : n = 2*m+1 := by dsimp [m]; omega
      by_cases z : n = 1
      · rw [z]; simp [g]
      · have n1 : n+1 = 2*(m+1) := by omega
        have ml : m < n := by dsimp [m]; omega
        have hh := ih m ml
        rw [n1, even, h1, odd]
        omega

theorem third_fourth (m : Nat) : g (4*m+3) = g (4*m+2)+1 := by
  have h2 : 4*m+2 = 2*(2*m+1) := by omega
  have h3 : 4*m+3 = 2*(2*m+1)+1 := by omega
  rw [h2,h3,even,odd]
  omega

theorem boundary (m : Nat) : g (4*m+3) ≠ g (4*m+4) ∨ g (4*m+4) ≠ g (4*m+6) := by
  have h3 : 4*m+3 = 2*(2*m+1)+1 := by omega
  have h4 : 4*m+4 = 2*(2*(m+1)) := by omega
  have h6 : 4*m+6 = 2*(2*(m+1)+1) := by omega
  rw [h3,h4,h6]
  simp only [even, odd]
  have h := increment m
  omega

theorem no_four_equal (n : Nat) :
    ¬ (a n = a (n+1) ∧ a (n+1) = a (n+2) ∧ a (n+2) = a (n+3)) := by
  intro ⟨h0,h1,h2⟩
  by_cases z : n = 0
  · subst n
    have hn : a 0 ≠ a 1 := by decide
    exact hn h0
  have aPos (i : Nat) (hi : i > 0) : a i = g i+1 := by simp [a, Nat.ne_of_gt hi]
  rw [aPos n (by omega), aPos (n+1) (by omega)] at h0
  rw [aPos (n+1) (by omega), aPos (n+2) (by omega)] at h1
  rw [aPos (n+2) (by omega), aPos (n+3) (by omega)] at h2
  let m := n/4
  have hn : n = 4*m+n%4 := by dsimp [m]; omega
  have ht := third_fourth m
  have hb := boundary m
  rcases show n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 by omega with hz|hz|hz|hz
  · have hN : n+2=4*m+2 := by omega
    have hM : n+3=4*m+3 := by omega
    rw [hN,hM] at h2
    omega
  · have hN : n+1=4*m+2 := by omega
    have hM : n+2=4*m+3 := by omega
    rw [hN,hM] at h1
    omega
  · have hN : n=4*m+2 := by omega
    have hM : n+1=4*m+3 := by omega
    rw [hM,hN] at h0
    omega
  · have hN : n=4*m+3 := by omega
    have hM : n+1=4*m+4 := by omega
    have hO : n+3=4*m+6 := by omega
    rw [hM,hN] at h0
    have he : g (n+1) = g (n+3) := by omega
    rw [hM,hO] at he
    omega

theorem examples :
    a 0 ≠ a 1 ∧ a 1 = a 2 ∧ a 2 ≠ a 3 ∧
    a 7 ≠ a 8 ∧ a 8 = a 9 ∧ a 9 = a 10 ∧ a 10 ≠ a 11 := by simp [a,g]

/-- Least significant digit first, without leading zeroes. -/
def bits (n : Nat) : List Bool :=
  if n = 0 then [] else (n % 2 == 1) :: bits (n/2)
termination_by n
decreasing_by omega

def onesPairs : List Bool → Nat
  | b :: c :: t => (if b && c then 1 else 0) + onesPairs (c::t)
  | _ => 0

theorem bit_count (n : Nat) : g n = onesPairs (bits n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < 2
    · have : n=0 ∨ n=1 := by omega
      rcases this with h|h <;> subst n <;> simp [g,bits,onesPairs]
    · have hi : n/2 < n := by omega
      have nz : n≠0 := by omega
      have nz2 : n/2≠0 := by omega
      have hd : bits (n/2) = ((n/2)%2 == 1) :: bits ((n/2)/2) := by
        rw [bits]; simp [nz2]
      have hb : bits n = (n%2 == 1) :: bits (n/2) := by
        rw [bits]; simp [nz]
      have c : (if (n % 2 == 1) && ((n/2)%2 == 1) then 1 else 0 : Nat)
          = (if n%4=3 then 1 else 0) := by
        simp only [Bool.and_eq_true, beq_iff_eq]
        congr 1
        apply propext; omega
      calc
        g n = g (n/2) + (if n % 4 = 3 then 1 else 0) := by rw [g]; simp [hn]
        _ = onesPairs (bits (n/2)) + (if n % 4 = 3 then 1 else 0) := by rw [ih _ hi]
        _ = onesPairs (bits n) := by
          rw [hb,hd,onesPairs,c,Nat.add_comm]

/-- Maximality includes the two neighboring indices where they exist. -/
def Plateau (n len : Nat) : Prop :=
  0 < len ∧ (∀ j, j < len → a (n+j) = a n) ∧
    (n=0 ∨ a (n-1) ≠ a n) ∧ a (n+len) ≠ a n

theorem plateau_lengths (len : Nat) :
    (∃ n, Plateau n len) ↔ (len=1 ∨ len=2 ∨ len=3) := by
  constructor
  · rintro ⟨n, hp, hflat, _, _⟩
    by_cases hl : len ≤ 3
    · omega
    · have e1 := hflat 1 (by omega)
      have e2 := hflat 2 (by omega)
      have e3 := hflat 3 (by omega)
      exact False.elim (no_four_equal n ⟨e1.symm, e1.trans e2.symm, e2.trans e3.symm⟩)
  · rintro (rfl | rfl | rfl)
    · refine ⟨0, by omega, ?_, Or.inl rfl, ?_⟩
      · intro j hj
        have : j=0 := by omega
        subst j
        rfl
      · exact examples.1.symm
    · refine ⟨1, by omega, ?_, Or.inr examples.1, ?_⟩
      · intro j hj
        rcases show j=0 ∨ j=1 by omega with h|h
        · subst j; rfl
        · subst j; exact examples.2.1.symm
      · intro hh
        exact examples.2.2.1 (examples.2.1.symm.trans hh.symm)
    · refine ⟨8, by omega, ?_, Or.inr examples.2.2.2.1, ?_⟩
      · intro j hj
        rcases show j=0 ∨ j=1 ∨ j=2 by omega with h|h|h
        · subst j; rfl
        · subst j; exact examples.2.2.2.2.1.symm
        · subst j; exact (examples.2.2.2.2.1.trans examples.2.2.2.2.2.1).symm
      · intro hh
        exact examples.2.2.2.2.2.2
          ((examples.2.2.2.2.1.trans examples.2.2.2.2.2.1).symm.trans hh.symm)

#print axioms A384890.plateau_lengths
#print axioms A384890.bit_count
#print axioms A384890.no_four_equal
#print axioms A384890.examples
end A384890
