import Lemmas.Wheel
import Certificates.Extras
import Lemmas.Factors
import Lemmas.Sieve
import Lemmas.Bridge
import Certificates.Tail
import Certificates.Prefix

namespace Sun

theorem cap_mono {r R : ℕ} (h : r ≤ R) : cap r ≤ cap R :=
  max_le_max le_rfl (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul h h) _))

theorem weaken {p H n d H' n' : ℕ} (h : Beats p H n d) (hH : H ≤ H') (hn : n' ≤ n) :
    Beats p H' n' d :=
  lt_of_le_of_lt (Nat.mul_le_mul_right p (Nat.pow_le_pow_left hn 2))
    (lt_of_lt_of_le h (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hH 2)))

def Numeric (p c : ℕ) : Prop :=
  let k := (Q p).card
  (k < 42 ∧ Beats p ((p-1)/c) (coeff k).1 (coeff k).2) ∨
    Beats p ((p-1)/c) (2^k) 1

theorem apply_sieve (ch : CharacterBounds) {p r : ℕ} (pr : p.Prime) (hp : 60 < p)
    (hr : Least p r) (num : ∀ c, 0 < c → c ≤ cap r → Numeric p c) : Target p := by
  letI : Fact p.Prime := ⟨pr⟩
  obtain ⟨a,b,c,A,tri,nr,up⟩ := construct hp hr
  have cp : 2 < c := by
    have := tri.1
    have := tri.2.1
    have := tri.2.2.1
    omega
  let H := (p-1)/c
  have fit : c*H ≤ p-1 := Nat.mul_div_le _ _
  have two : 2*H < p := by have := Nat.mul_le_mul_right H cp.le; omega
  have n := num c (by omega) up
  have pos : 0 < H := by
    by_contra! hz
    have e : (p-1)/c = 0 := Nat.eq_zero_of_le_zero hz
    simp [Numeric,Beats,e] at n
  obtain ⟨est,full⟩ := ch p A H pr hp nr pos two
  suffices ex : ∃ t, 0 < t ∧ t ≤ H ∧ ∀ q ∈ Q p, Pass p A t q by
    obtain ⟨t,ht,le,good⟩ := ex
    exact finish (by omega) tri nr ht le good
  rcases n with ⟨hk,cut⟩|cut
  · apply sieve (est hk)
    have e := coefficient_identity ⟨(Q p).card,hk⟩
    change coeff (Q p).card = _ at e
    rw [e] at cut
    exact cut
  · apply sieve full
    exact weaken cut le_rfl (by simp)

theorem in_bin (ch : CharacterBounds) {p : ℕ} (pr : p.Prime) (hp : 60 < p)
    {b : Bin} (mem : b ∈ bins) (lo : b.lo ≤ p) (hi : p < b.hi) (small : Small p b.R)
    (top : p < 10^74) : Target p := by
  obtain ⟨r,hr,le⟩ := small
  have low := (factors pr (by omega)).1
  have k : (Q p).card < 42 := by
    by_contra! h
    rw [min_eq_right h] at low
    exact (not_lt_of_ge low) (top.trans primorial_stop)
  rw [min_eq_left k.le] at low
  exact apply_sieve ch pr hp hr (fun c hc up =>
    .inl ⟨k,interval mem k low lo hi hc (up.trans (cap_mono le))⟩)

theorem analytic (ch : CharacterBounds) (dec : DecimalBound) {p : ℕ} (pr : p.Prime)
    (lo : 10^17 ≤ p) : Target p := by
  obtain ⟨m,l,h,u⟩ := digits lo
  have sm := dec p m pr l h u
  by_cases hm : m < 74
  · have mem : decade m ∈ bins := by
      apply List.mem_append.mpr
      right
      exact List.mem_map.mpr ⟨m-17,List.mem_range.mpr (by omega),by simp [Nat.add_sub_of_le l]⟩
    exact in_bin ch pr (by omega) mem h u sm
      (u.trans_le (Nat.pow_le_pow_right (by decide) hm))
  obtain ⟨r,hr,hr'⟩ := sm
  apply apply_sieve ch pr (by omega) hr
  intro c hc cu
  right
  apply tail (by omega : 74 ≤ m) h hc _ (Nat.pow_pos (by decide)) (factors pr (by omega)).2
  have r2 : r ≤ (3*(m+1))^2 := by
    have : (7*(m+1))^2 ≤ 9*(3*(m+1))^2 := by nlinarith
    omega
  have large : 17 ≤ (3*(m+1))^4 := by
    exact le_trans (by decide : 17 ≤ 3^4) (Nat.pow_le_pow_left (by omega) _)
  have r4 := Nat.mul_le_mul r2 r2
  rw [← pow_add] at r4
  exact cu.trans (max_le large (by change (r*r+1)/2 ≤ (3*(m+1))^(2+2); omega))

def MediumPass (p : ℕ) :=
  ∃ r, Least p r ∧ ∀ k : ℕ, k < 42 → floorP k ≤ p →
    Beats p ((p-1)/cap r) (coeff k).1 (coeff k).2

structure Record where
  p : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  factors : List ℕ

def Valid (db : List Record) :=
  db.all (fun x => checkWitness x.p x.a x.b x.c x.factors) = true

theorem lookup {db : List Record} (valid : Valid db) {p : ℕ} (mem : p ∈ db.map Record.p) :
    HasCertificate p := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  exact ⟨x.a,x.b,x.c,x.factors,List.all_eq_true.mp valid x hx⟩

/-- Outstanding exhaustiveness claims. The individual certificates are
checked by a separate predicate, with its own soundness theorem. -/
def FiniteCoverage (keys : List ℕ) : Prop :=
  (∀ p : ℕ, p.Prime → 100 ≤ p → p ≤ 2000000 → p ∈ keys) ∧
  (∀ p : ℕ, p.Prime → 2000000 < p → p < 10^9 → ¬ MediumPass p → p ∈ keys) ∧
  (∀ p : ℕ, p.Prime → 10^9 ≤ p → p < 10^12 →
    let R := if p < 10^10 then 37 else if p < 10^11 then 61 else 109
    ∀ neg, Generated p neg →
      (∀ q : ℕ, q.Prime → 23 < q → q ≤ R → SquareAt p q neg) → p ∈ keys)

private theorem via_cert {p : ℕ} (pr : p.Prime) (hp : 7 < p) (w : HasCertificate p) : Target p := by
  letI : Fact p.Prime := ⟨pr⟩
  obtain ⟨a,b,c,qs,ok⟩ := w
  exact check_sound hp ok

theorem reduction (ch : CharacterBounds) (db : List Record) (valid : Valid db)
    (fin : FiniteCoverage (db.map Record.p)) (qr : Reciprocity)
    (tbl : Tables) (dec : DecimalBound) : Conjecture := by
  intro p pr hp
  by_cases x : p < 100
  · exact small_primes pr hp x
  by_cases y : p ≤ 2000000
  · exact via_cert pr hp <| lookup valid (fin.1 p pr (by omega) y)
  by_cases z : p < 10^9
  · by_cases pass : MediumPass p
    · obtain ⟨r,hr,tests⟩ := pass
      have low := (factors pr hp).1
      have k : (Q p).card < 42 := by
        by_contra! h
        rw [min_eq_right h] at low
        have := primorial_stop
        omega
      rw [min_eq_left k.le] at low
      apply apply_sieve ch pr (by omega) hr
      intro c hc cu
      left
      refine ⟨k,weaken (tests _ k low) ?_ le_rfl⟩
      exact (Nat.le_div_iff_mul_le hc).2 ((Nat.mul_le_mul_left _ cu).trans (Nat.div_mul_le_self _ _))
    · exact via_cert pr hp <| lookup valid (fin.2.1 p pr (by omega) z pass)
  by_cases an : 10^17 ≤ p
  · exact analytic ch dec pr an
  have use : ∀ b ∈ gaps, b.lo ≤ p → p < b.hi → Small p b.R → Target p :=
    fun b mem lo hi sm => in_bin ch pr (by omega) (List.mem_append.mpr (.inl
      (List.mem_cons.mpr (.inr mem)))) lo hi sm (by omega)
  by_cases w : p < 10^12
  · let R := if p < 10^10 then 37 else if p < 10^11 then 61 else 109
    by_cases sm : Small p R
    · unfold R at sm
      split_ifs at sm
      · exact use ⟨10^9,10^10,37⟩ (by simp [gaps]) (by dsimp; omega) (by dsimp; omega) sm
      · exact use ⟨10^10,10^11,61⟩ (by simp [gaps]) (by dsimp; omega) (by dsimp; omega) sm
      · exact use ⟨10^11,10^12,109⟩ (by simp [gaps]) (by dsimp; omega) (by dsimp; omega) sm
    · have aux : ∀ neg, Wheel p R neg → Target p := by
        intro neg wh
        exact via_cert pr hp <| lookup valid <| fin.2.2 p pr (by omega) w neg
          (wheel_complete (by omega) w (by unfold R; split_ifs <;> omega) wh)
          (fun q pq l u => wh.2 q pq (by omega) u)
      exact (bridge qr pr hp (by unfold R; split_ifs <;> omega)
        (by unfold R; split_ifs <;> omega) sm).elim (aux false) (aux true)
  obtain ⟨t1,t2,t3,t4⟩ := tbl
  by_cases b0 : p < 10^13
  · exact use ⟨10^12,10^13,157⟩ (by simp [gaps]) (by dsimp; omega) (by dsimp; omega)
      (from_tables qr pr hp (by decide) (by dsimp; omega) t1 (by omega) (by omega))
  by_cases b1 : p < 10^14
  · exact use ⟨10^13,10^14,179⟩ (by simp [gaps]) (by dsimp; omega) (by dsimp; omega)
      (from_tables qr pr hp (by decide) (by dsimp; omega) t2 (by omega) (by omega))
  by_cases b2 : p < 10^15
  · exact use ⟨10^14,10^15,193⟩ (by simp [gaps]) (by dsimp; omega) (by dsimp; omega)
      (from_tables qr pr hp (by decide) (by dsimp; omega) t3 (by omega) (by omega))
  exact use ⟨10^15,3*10^18,263⟩ (by simp [gaps]) (by dsimp; omega) (by dsimp; omega)
      (from_tables qr pr hp (by decide) (by dsimp; omega) t4 (by omega) (by omega))

end Sun
#print axioms Sun.autocorrelation
#print axioms Sun.total_weight
#print axioms Sun.medium_coefficients
#print axioms Sun.medium_stop
#print axioms Sun.taylor8
#print axioms Sun.odd_count
#print axioms Sun.exact_bins
#print axioms Sun.primorial_stop
#print axioms Sun.threshold
#print axioms Sun.transport
#print axioms Sun.interval
#print axioms Sun.small_primes
#print axioms Sun.growth
#print axioms Sun.tail
#print axioms Sun.mpow_ok
#print axioms Sun.check_sound
#print axioms Sun.scale
#print axioms Sun.odd_triangle
#print axioms Sun.cast_ne
#print axioms Sun.construct
#print axioms Sun.fermat
#print axioms Sun.nonsquare
#print axioms Sun.primitive
#print axioms Sun.finish
#print axioms Sun.small_of_nr
#print axioms Sun.bridge
#print axioms Sun.from_tables
#print axioms Sun.digits
#print axioms Sun.factors
#print axioms Sun.union_bound
#print axioms Sun.rational_gap
#print axioms Sun.sieve
#print axioms Sun.coefficient_identity
#print axioms Sun.lifted
#print axioms Sun.wheel_complete
#print axioms Sun.cap_mono
#print axioms Sun.weaken
#print axioms Sun.apply_sieve
#print axioms Sun.in_bin
#print axioms Sun.analytic
#print axioms Sun.lookup
#print axioms Sun.reduction
