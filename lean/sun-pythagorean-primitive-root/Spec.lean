import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Units
import Mathlib.NumberTheory.ArithmeticFunction
import Certificates.Intervals

namespace Sun

def Triangle (a b c A : ℕ) : Prop :=
  0 < a ∧ a < b ∧ b < c ∧ a^2+b^2 = c^2 ∧ a*b = 2*A

def Target (p : ℕ) : Prop :=
  ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ c < p ∧ a^2 + b^2 = c^2 ∧
    2 ∣ a*b ∧ orderOf (↑(a*b/2) : ZMod p) = p-1

def Conjecture : Prop := ∀ p : ℕ, p.Prime → 7 < p → Target p

def NR (p A : ℕ) : Prop :=
  (A : ZMod p) ≠ 0 ∧ (A : ZMod p)^((p-1)/2) ≠ 1

def Least (p r : ℕ) : Prop :=
  1 < r ∧ r < p ∧ NR p r ∧ ∀ n : ℕ, 0 < n → n < r → (n : ZMod p)^((p-1)/2) = 1

def Q (p : ℕ) := (p-1).primeFactors.erase 2

def Pass (p A t q : ℕ) : Prop := (↑(A*t^2) : ZMod p)^((p-1)/q) ≠ 1

end Sun
