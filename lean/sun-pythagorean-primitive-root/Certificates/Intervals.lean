import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Sun

def primes : List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
   101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191]

def floorP (k : ℕ) := 2 * ((primes.take k).foldl (· * ·) 1) + 1
def cap (r : ℕ) := max 17 ((r*r+1)/2)
def core (k : ℕ) := if k < 2 then 0 else if k < 12 then 1 else if k < 34 then 2 else 3

/-- Unreduced numerator and denominator of the remaining density. -/
def density (qs : List ℕ) : ℕ × ℕ :=
  qs.foldl (fun z q => (z.1*q-z.2, z.2*q)) (1,1)

def coeff (k : ℕ) : ℕ × ℕ :=
  let j := core k
  let z := density ((primes.take k).drop j)
  if j = k then (2^j-1,1)
  else ((2*2^j-1)*z.1 + 2^j*(k-j-1)*z.2, z.1)

structure Bin where
  lo : ℕ
  hi : ℕ
  R : ℕ

def gaps : List Bin :=
  [⟨10^9,10^10,37⟩,⟨10^10,10^11,61⟩,⟨10^11,10^12,109⟩,
   ⟨10^12,10^13,157⟩,⟨10^13,10^14,179⟩,⟨10^14,10^15,193⟩,⟨10^15,3*10^18,263⟩]

def decade (m : ℕ) : Bin := ⟨10^m,10^(m+1),(7*(m+1))^2/9⟩
def bins := (⟨2000001,10^9,11⟩ : Bin) :: gaps ++ (List.range 57).map (fun i => decade (17+i))

def check (b : Bin) (k : ℕ) : Bool :=
  let P := max b.lo (floorP k)
  let c := cap b.R
  let z := coeff k
  decide (b.hi ≤ floorP k ∨ (c+1 < P ∧ 0 < z.2 ∧
    (P-c-1)^2*z.2^2 > c^2*z.1^2*P))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem exact_bins : bins.all (fun b => (List.range 42).all (check b)) = true := by
  decide +kernel

theorem primorial_stop : 10^74 < floorP 42 := by decide +kernel

theorem threshold :
    (2^54 * (7*75)^4)^8 < (10 : ℕ)^(74*3)*3^32 ∧
    2*((7*75)^4+3^4) < (10 : ℕ)^74*3^4 := by decide +kernel


def Beats (p H n d : ℕ) : Prop := n^2*p < H^2*d^2

theorem transport {P p c C n d : ℕ} (lo : P ≤ p) (cp : 0 < c) (cc : c ≤ C)
    (big : C+1 < P) (ineq : C^2*n^2*P < (P-C-1)^2*d^2) :
    Beats p ((p-1)/c) n d := by
  let H := (p-1)/c
  have hc : p ≤ c*H+c+1 := by
    have h : c*H+(p-1)%c = p-1 := Nat.div_add_mod _ _
    have := Nat.mod_lt (p-1) cp
    omega
  have hh : p ≤ C*H+C+1 := by have := Nat.mul_le_mul_right H cc; omega
  have he : P-C-1+C+1 = P := by omega
  have h1 : P-C-1 ≤ C*H := by omega
  have h2 : (P-C-1)*p ≤ (C*H)*P := by
    nlinarith only [Nat.mul_le_mul_right P hh, Nat.mul_le_mul_left (C+1) lo,
      congrArg (fun x => x*p) he]
  have h3 := Nat.mul_le_mul h1 h2
  change n^2*p < H^2*d^2
  apply Nat.lt_of_mul_lt_mul_right (a := C^2*P)
  calc
    _ = C^2*n^2*P*p := by ring
    _ < (P-C-1)^2*d^2*p := Nat.mul_lt_mul_of_pos_right ineq (by omega)
    _ = (P-C-1)*((P-C-1)*p)*d^2 := by ring
    _ ≤ (C*H)*(C*H*P)*d^2 := Nat.mul_le_mul_right _ h3
    _ = _ := by ring

theorem interval {b : Bin} (hb : b ∈ bins) {k p c : ℕ}
    (hk : k < 42) (hp : floorP k ≤ p) (hl : b.lo ≤ p) (hu : p < b.hi)
    (hc : 0 < c) (hc' : c ≤ cap b.R) :
    Beats p ((p-1)/c) (coeff k).1 (coeff k).2 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp exact_bins b hb) k (List.mem_range.mpr hk)
  simp only [check, decide_eq_true_eq] at h
  rcases h with h | ⟨h,_,h'⟩
  · omega
  exact transport (max_le hl hp) hc hc' h h'

end Sun
