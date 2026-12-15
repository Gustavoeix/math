import Lemmas.Bridge

namespace Sun
open scoped Classical

def modulus : List ℕ → ℕ
  | [] => 8
  | q::qs => modulus qs * q

noncomputable def roots : List ℕ → List ℕ
  | [] => [1]
  | q::qs => ((roots qs).flatMap fun a =>
      (List.range q).map (fun t => a + modulus qs*t)).filter
        (fun r => decide (SquareAt r q false))

theorem lifted (qs : List ℕ) (pos : ∀ q ∈ qs, 0 < q) (r : ℕ)
    (lt : r < modulus qs) (one : r%8=1) (sq : ∀ q ∈ qs, SquareAt r q false) :
    r ∈ roots qs := by
  induction qs generalizing r with
  | nil =>
    rw [modulus] at lt
    rw [Nat.mod_eq_of_lt lt] at one
    simp [roots,one]
  | cons q qs ih =>
    have ps : ∀ i ∈ qs, 0 < i := fun i hi => pos i (List.mem_cons_of_mem _ hi)
    have dvd : 8 ∣ modulus qs ∧ ∀ i ∈ qs, i ∣ modulus qs := by
      clear ih ps sq lt pos
      induction qs with
      | nil => simp [modulus]
      | cons a l h =>
        rw [modulus]
        refine ⟨dvd_mul_of_dvd_left h.1 _,?_⟩
        intro i hi
        rcases List.mem_cons.mp hi with e|e
        · subst i; exact dvd_mul_left _ _
        · exact dvd_mul_of_dvd_left (h.2 i e) _
    rw [modulus] at lt
    have mp : 0 < modulus qs := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt lt)
    have mem : r % modulus qs ∈ roots qs := by
      apply ih ps _ (Nat.mod_lt _ mp) ((Nat.mod_mod_of_dvd _ dvd.1).trans one)
      intro i hi
      obtain ⟨x,hx,e⟩ := sq i (List.mem_cons_of_mem _ hi)
      refine ⟨x,hx,?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at e ⊢
      exact e.trans ((ZMod.eq_iff_modEq_nat i).mpr (Nat.mod_mod_of_dvd r (dvd.2 i hi))).symm
    rw [roots]
    refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_,mem,List.mem_map.mpr
      ⟨r/modulus qs,List.mem_range.mpr ((Nat.div_lt_iff_lt_mul mp).mpr
        (by rw [mul_comm]; exact lt)),Nat.mod_add_div _ _⟩⟩,decide_eq_true (sq q (by simp))⟩

def wheelPrimes := [23,19,17,13,11,7,5,3]
def M := 892371480

def Generated (p : ℕ) (neg : Bool) : Prop :=
  ∃ block a, 10^9/M ≤ block ∧ block ≤ 10^12/M ∧ a ∈ roots wheelPrimes ∧
    p = block*M + (if neg then M-a else a)

theorem wheel_complete {p R : ℕ} {neg : Bool} (lo : 10^9 ≤ p) (hi : p < 10^12)
    (bound : 23 ≤ R) (h : Wheel p R neg) : Generated p neg := by
  have ok : ∀ q ∈ wheelPrimes, Nat.Prime q ∧ 2 < q ∧ q ≤ 23 ∧ q ∣ M := by
    simp only [wheelPrimes,List.mem_cons,List.not_mem_nil,or_false]
    intro q e
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have rem := Nat.mod_lt p (by decide : 0 < M)
  have eight : p%M%8 = (if neg then 7 else 1) :=
    (Nat.mod_mod_of_dvd p (by decide : 8 ∣ M)).trans h.1
  let a := if neg then M-p%M else p%M
  have lt : a < M := by cases neg <;> simp [a,M] at * <;> omega
  have one : a%8=1 := by cases neg <;> simp [a,M] at * <;> omega
  refine ⟨p/M,a,Nat.div_le_div_right lo,Nat.div_le_div_right hi.le,?_,?_⟩
  · apply lifted _ (fun q hq => (ok q hq).1.pos) a lt one
    intro q hq
    obtain ⟨pr,l,u,d⟩ := ok q hq
    obtain ⟨x,nx,e⟩ := h.2 q pr l (u.trans bound)
    have cast : (↑(p%M) : ZMod q) = ↑p := (ZMod.eq_iff_modEq_nat q).mpr (Nat.mod_mod_of_dvd p d)
    have zero := (ZMod.natCast_zmod_eq_zero_iff_dvd M q).mpr d
    refine ⟨x,nx,?_⟩
    cases neg <;> simp [a,Nat.cast_sub rem.le,zero,cast] at e ⊢ <;> exact e
  · have eq := Nat.mod_add_div p M
    rw [mul_comm M] at eq
    cases neg <;> simp [a] <;> omega

end Sun
