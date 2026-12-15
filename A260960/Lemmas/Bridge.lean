import Lemmas.Algebra

namespace Sun

def Small (p R : ℕ) := ∃ r, Least p r ∧ r ≤ R

theorem small_of_nr {p x R : ℕ} [Fact p.Prime] (xr : x ≤ R)
    (rp : R < p) (nx : NR p x) : Small p R := by
  classical
  have ex : ∃ n, NR p n := ⟨x,nx⟩
  let r := Nat.find ex
  have hr : NR p r := Nat.find_spec ex
  have lb : 1 < r := by
    by_cases z : r = 0
    · exact (hr.1 (by simp [z])).elim
    by_cases o : r = 1
    · exact (hr.2 (by simp [o])).elim
    omega
  have le : r ≤ R := (Nat.find_min' ex nx).trans xr
  refine ⟨r,⟨lb,le.trans_lt rp,hr,?_⟩,le⟩
  intro n hn nr
  by_contra h
  exact Nat.find_min ex nr ⟨cast_ne hn (by omega),h⟩

def SquareAt (n q : ℕ) (neg : Bool) :=
  ∃ x : ZMod q, x ≠ 0 ∧ x^2 = if neg then -(n : ZMod q) else (n : ZMod q)

def Wheel (n R : ℕ) (neg : Bool) :=
  n%8 = (if neg then 7 else 1) ∧
    ∀ q : ℕ, q.Prime → 2 < q → q ≤ R → SquareAt n q neg

/-- Supplement at 2 and the two signed reciprocity cases needed here. -/
def Reciprocity : Prop :=
  ∀ p : ℕ, p.Prime → 7 < p →
    ((↑(2:ℕ) : ZMod p)^((p-1)/2) = 1 → p%8=1 ∨ p%8=7) ∧
    ∀ q : ℕ, q.Prime → 2 < q → q < p →
      (↑q : ZMod p)^((p-1)/2) = 1 →
      (p%8=1 → SquareAt p q false) ∧ (p%8=7 → SquareAt p q true)

theorem bridge (qr : Reciprocity) {p R : ℕ} (pr : p.Prime) (hp : 7 < p)
    (lr : 2 ≤ R) (up : R < p) (no : ¬ Small p R) :
    Wheel p R false ∨ Wheel p R true := by
  letI : Fact p.Prime := ⟨pr⟩
  have yes : ∀ q : ℕ, 0 < q → q ≤ R → (↑q : ZMod p)^((p-1)/2) = 1 := by
    intro q hq le
    by_contra h
    exact no (small_of_nr le up ⟨cast_ne hq (by omega),h⟩)
  obtain ⟨two,odd⟩ := qr p pr hp
  rcases two (yes 2 (by decide) lr) with h|h
  · exact .inl ⟨h,fun q hq l u =>
      (odd q hq l (by omega) (yes q hq.pos u)).1 h⟩
  · exact .inr ⟨h,fun q hq l u =>
      (odd q hq l (by omega) (yes q hq.pos u)).2 h⟩

def Limits (R L N : ℕ) :=
  (∀ n : ℕ, 0 < n → (¬ ∃ a : ℕ, n = a^2) → Wheel n R false → L ≤ n) ∧
  (∀ n : ℕ, 0 < n → Wheel n R true → N ≤ n)

def Tables : Prop :=
  Limits 157 112434732901969 47375970146951 ∧
  Limits 179 178936222537081 493092541684679 ∧
  Limits 193 2854909648103881 1088144332169831 ∧
  Limits 263 10198100582046287689 3546374752298322551

theorem from_tables (qr : Reciprocity) {p R L N : ℕ} (pr : p.Prime)
    (hp : 7 < p) (lr : 2 ≤ R) (up : R < p) (lim : Limits R L N)
    (pl : p < L) (pn : p < N) : Small p R := by
  have ns : ¬ ∃ a : ℕ, p = a^2 := by
    rintro ⟨a,h⟩
    rw [pow_two] at h
    have ha := pr.eq_one_or_self_of_dvd a ⟨a,h⟩
    rcases ha with ha|ha
    · rw [ha] at h; omega
    · rw [ha] at h; nlinarith
  by_contra no
  rcases bridge qr pr hp lr up no with h|h
  · exact (Nat.not_le_of_gt pl) (lim.1 p pr.pos ns h)
  · exact (Nat.not_le_of_gt pn) (lim.2 p pr.pos h)

/-- Integer consequence required of the analytic least-nonresidue bound. -/
def DecimalBound : Prop :=
  ∀ p m : ℕ, p.Prime → 17 ≤ m → 10^m ≤ p → p < 10^(m+1) →
    Small p ((7*(m+1))^2/9)

theorem digits {p : ℕ} (h : 10^17 ≤ p) :
    ∃ m : ℕ, 17 ≤ m ∧ 10^m ≤ p ∧ p < 10^(m+1) := by
  have ex : ∃ n : ℕ, p < 10^n := ⟨p,Nat.lt_pow_self (by decide)⟩
  have u := Nat.find_spec ex
  have v := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp (h.trans_lt u)
  refine ⟨Nat.find ex - 1,by omega,le_of_not_gt (Nat.find_min ex (by omega)),?_⟩
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find ex)]

end Sun
