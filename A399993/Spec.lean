import Mathlib.NumberTheory.ArithmeticFunction

namespace Hussain

def tau (k : ℕ) : ℕ := k.divisors.card

def Admissible (n m : ℕ) : Prop :=
  0 < m ∧ m.Coprime (7 * 13 * 17) ∧ tau (m ^ 2) = 2 * n - 1

def Progression (n x y z : ℕ) : Prop :=
  0 < x ∧ x < y ∧ y < z ∧ x ^ 2 + z ^ 2 = 2 * y ^ 2 ∧
  tau (x ^ 2) = 6 * n - 3 ∧ tau (y ^ 2) = 6 * n - 3 ∧ tau (z ^ 2) = 6 * n - 3

def Middles (n : ℕ) : Set ℕ :=
  {a | ∃ x y z, Progression n x y z ∧ a = y ^ 2}

/-- OEIS A399993, original conjecture for indices starting at 1. -/
def Conjecture : Prop :=
  ∀ n : ℕ, 0 < n → ∀ m, IsLeast {r | Admissible n r} m →
    IsLeast (Middles n) (169 * m ^ 2)

end Hussain
