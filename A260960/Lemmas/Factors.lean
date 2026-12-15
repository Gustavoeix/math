import Spec

namespace Sun
open Finset

def before (n : ℕ) := (List.range n).filter (fun x => decide (x ≠ 2 ∧ x.Prime))

private theorem ranks : ∀ k : Fin 42,
    (before (primes[k.val]?.getD 1)).length ≤ k.val ∧
    floorP (k.val+1) = (floorP k.val-1)*(primes[k.val]?.getD 1)+1 := by
  decide +kernel

private theorem count {s : Finset ℕ} (ok : ∀ q ∈ s, q ≠ 2 ∧ q.Prime)
    (ne : s.Nonempty) {x : ℕ} (h : (before x).length < s.card) : x ≤ s.max' ne := by
  apply Nat.le_of_not_gt
  intro lt
  have sub : s ⊆ (before x).toFinset := by
    intro q hq
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_range.mpr ((s.le_max' q hq).trans_lt lt), decide_eq_true (ok q hq)⟩)
  exact (Nat.not_le_of_gt h) ((card_le_card sub).trans (List.toFinset_card_le _))

private theorem both (k : ℕ) (s : Finset ℕ) (hs : s.card = k)
    (ok : ∀ q ∈ s, q ≠ 2 ∧ q.Prime) :
    floorP (min k 42) ≤ 2*(∏ q ∈ s, q)+1 ∧
    (2^k)^7 ≤ (2^42)^7*(∏ q ∈ s, q) := by
  induction k generalizing s with
  | zero =>
    have es := card_eq_zero.mp hs
    subst s
    rw [prod_empty]
    decide +kernel
  | succ k ih =>
    have ne : s.Nonempty := card_pos.mp (by omega)
    let x := s.max' ne
    have hx : x ∈ s := s.max'_mem ne
    have xp := (ok x hx).2.pos
    obtain ⟨low,high⟩ := ih (s.erase x) (by rw [card_erase_of_mem hx,hs]; rfl)
      (fun q hq => ok q (mem_of_mem_erase hq))
    rw [← prod_erase_mul s (fun i => i) hx]
    let v := ∏ q ∈ s.erase x, q
    constructor
    · by_cases hk : k < 42
      · have hh : (before (primes[k]?.getD 1)).length ≤ k ∧
            floorP (k+1) = (floorP k-1)*(primes[k]?.getD 1)+1 := ranks ⟨k,hk⟩
        have xx : primes[k]?.getD 1 ≤ x := count ok ne (hh.1.trans_lt (by omega))
        rw [min_eq_left (by omega : k+1 ≤ 42),hh.2,← mul_assoc]
        rw [min_eq_left hk.le] at low
        exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) xx) _
      · rw [min_eq_right (by omega : 42 ≤ k+1)]
        rw [min_eq_right (by omega : 42 ≤ k)] at low
        exact low.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2
          (Nat.le_mul_of_pos_right v xp)) _)
    · by_cases hk : k < 42
      · have vp : 0 < v*x := Nat.mul_pos (Finset.prod_pos (s := s.erase x) (f := fun i => i)
          (fun i hi => (ok i (mem_of_mem_erase hi)).2.pos)) xp
        exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2)
          (show k+1 ≤ 42 by omega)) 7).trans (Nat.le_mul_of_pos_right _ vp)
      · have xx : 128 ≤ x := count ok ne (lt_of_le_of_lt
          (by decide +kernel : (before 128).length ≤ 42) (by omega))
        rw [pow_succ 2 k, mul_pow, ← mul_assoc]
        exact Nat.mul_le_mul high xx

theorem factors {p : ℕ} (hp : p.Prime) (h : 7 < p) :
    floorP (min (Q p).card 42) ≤ p ∧ (2^(Q p).card)^7 ≤ (2^42)^7*p := by
  have odd := hp.eq_two_or_odd
  have two : 2 ∈ (p-1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by omega, by omega⟩
  have le := Nat.le_of_dvd (by omega : 0 < p-1) (Nat.prod_primeFactors_dvd (p-1))
  rw [← mul_prod_erase _ (fun q => q) two] at le
  change 2*(∏ q ∈ Q p, q) ≤ p-1 at le
  obtain ⟨a,b⟩ := both _ (Q p) rfl (fun q hq =>
    ⟨(mem_erase.mp hq).1,Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2⟩)
  exact ⟨by omega,b.trans (Nat.mul_le_mul_left _ (by omega))⟩

end Sun
