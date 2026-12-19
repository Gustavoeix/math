import Std.Tactic

namespace A377113
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev State := Int × Int × Int × Int

def step (s : State) : State :=
  (s.2.1, s.2.2.1, s.2.2.2,
    (12 * s.2.2.2 - 44 * s.2.2.1 + 48 * s.2.1 + 8 * s.1) % 167)

def state : Nat → State
  | 0 => (1, 3, 14, 72)
  | n + 1 => step (state n)

theorem closedCycle : state 166 = state 0 := by decide

theorem finiteNonzero : ∀ i : Fin 166, (state i.val).1 ≠ 0 := by decide

theorem state_period (n : Nat) : state (n + 166) = state n := by
  induction n with
  | zero => exact closedCycle
  | succ n ih =>
    rw [Nat.succ_add]
    exact congrArg step ih

theorem state_reduce (n : Nat) : state n = state (n % 166) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 166
    · rw [Nat.mod_eq_of_lt h]
    · have hlt : n - 166 < n := by omega
      have heq : n - 166 + 166 = n := by omega
      calc
        state n = state (n - 166 + 166) := congrArg state heq.symm
        _ = state (n - 166) := state_period _
        _ = state ((n - 166) % 166) := ih _ hlt
        _ = state (n % 166) := by
          apply congrArg state
          calc
            (n - 166) % 166 = (n - 166 + 166) % 166 := by simp
            _ = n % 166 := congrArg (fun k : Nat => k % 166) heq

theorem allStateNonzero (n : Nat) : (state n).1 ≠ 0 := by
  rw [state_reduce n]
  exact finiteNonzero ⟨n % 166, Nat.mod_lt _ (by decide)⟩

def pack (a : Nat → Int) (n : Nat) : State :=
  (a n % 167, a (n+1) % 167, a (n+2) % 167, a (n+3) % 167)

private theorem addMod {a b c d : Int}
    (h₁ : a % 167 = c % 167) (h₂ : b % 167 = d % 167) :
    (a + b) % 167 = (c + d) % 167 := by
  rw [Int.add_emod a b, Int.add_emod c d, h₁, h₂]

private theorem subMod {a b c d : Int}
    (h₁ : a % 167 = c % 167) (h₂ : b % 167 = d % 167) :
    (a - b) % 167 = (c - d) % 167 := by
  rw [Int.sub_emod a b, Int.sub_emod c d, h₁, h₂]

private theorem mulMod (a b : Int) :
    (a * (b % 167)) % 167 = (a * b) % 167 := by
  rw [Int.mul_emod a (b % 167), Int.emod_emod, ← Int.mul_emod]

def Recurrence (a : Nat → Int) : Prop :=
  ∀ n, a (n+4) = 12 * a (n+3) - 44 * a (n+2) + 48 * a (n+1) + 8 * a n

theorem packStep (a : Nat → Int) (h : Recurrence a) (n : Nat) :
    pack a (n+1) = step (pack a n) := by
  have hm := addMod (addMod
    (subMod (mulMod 12 (a (n+3))) (mulMod 44 (a (n+2))))
    (mulMod 48 (a (n+1)))) (mulMod 8 (a n))
  simpa [pack, step, h n] using hm.symm

theorem pack_eq_state (a : Nat → Int)
    (a0 : a 0 = 1) (a1 : a 1 = 3) (a2 : a 2 = 14) (a3 : a 3 = 72)
    (h : Recurrence a) (n : Nat) : pack a n = state n := by
  induction n with
  | zero => simp [pack, state, a0, a1, a2, a3]
  | succ n ih => rw [packStep a h, ih]; rfl

theorem not_dvd (a : Nat → Int)
    (a0 : a 0 = 1) (a1 : a 1 = 3) (a2 : a 2 = 14) (a3 : a 3 = 72)
    (h : Recurrence a) (n : Nat) : ¬ (167 : Int) ∣ a n := by
  have heq := congrArg Prod.fst (pack_eq_state a a0 a1 a2 a3 h n)
  intro hd
  exact allStateNonzero n (heq.symm.trans (Int.emod_eq_zero_of_dvd hd))

/- Multiplication by \(3+u+v\) on the basis \(1,u,v,uv\) with
   \(u^2=2,\ v^2=3\).  This is the coefficient model of the OEIS
   defining radical power; no real-number approximation is used. -/
def mulRoot (s : State) : State :=
  (3 * s.1 + 2 * s.2.1 + 3 * s.2.2.1,
    s.1 + 3 * s.2.1 + 3 * s.2.2.2,
    s.1 + 3 * s.2.2.1 + 2 * s.2.2.2,
    s.2.1 + s.2.2.1 + 3 * s.2.2.2)

def coefficients : Nat → State
  | 0 => (1, 0, 0, 0)
  | n + 1 => mulRoot (coefficients n)

def rationalCoefficient (n : Nat) : Int := (coefficients n).1

private theorem rootRec (s : State) :
    (mulRoot (mulRoot (mulRoot (mulRoot s)))).1 =
      12 * (mulRoot (mulRoot (mulRoot s))).1
      - 44 * (mulRoot (mulRoot s)).1 + 48 * (mulRoot s).1 + 8 * s.1 := by
  rcases s with ⟨a, b, c, d⟩
  simp only [mulRoot]
  omega

theorem coefficientRecurrence : Recurrence rationalCoefficient := by
  intro n
  exact rootRec (coefficients n)

theorem noDivisibleRationalCoefficient (n : Nat) :
    ¬ (167 : Int) ∣ rationalCoefficient n :=
  not_dvd rationalCoefficient (by decide) (by decide) (by decide) (by decide)
    coefficientRecurrence n

#print axioms closedCycle
#print axioms finiteNonzero
#print axioms not_dvd
#print axioms noDivisibleRationalCoefficient
end A377113
