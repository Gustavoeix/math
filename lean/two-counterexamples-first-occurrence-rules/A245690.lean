import Lean
namespace A245690

abbrev Prime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Fin (Nat.sqrt n + 1), 2 ≤ d.val → n % d.val ≠ 0
theorem prime_iff_divisors (n : Nat) :
    Prime n ↔ 2 ≤ n ∧ (∀ d : Nat, d ∣ n → d = 1 ∨ d = n) := by
  constructor
  · rintro ⟨h2,htest⟩
    refine ⟨h2, ?_⟩
    intro d hd
    have hnpos : 0 < n := by omega
    have hdpos := Nat.pos_of_dvd_of_pos hd hnpos
    have hdle := Nat.le_of_dvd hnpos hd
    by_cases h1 : d = 1
    · exact Or.inl h1
    · by_cases he : d = n
      · exact Or.inr he
      · have hd2 : 2 ≤ d := by omega
        obtain ⟨k,hk⟩ := hd
        have hk2 : 2 ≤ k := by
          by_cases hz : k = 0
          · simp [hz] at hk
            omega
          · by_cases ho : k = 1
            · simp [ho] at hk
              omega
            · omega
        by_cases hb : d < n.sqrt+1
        · exact False.elim (htest ⟨d,hb⟩ hd2
            (Nat.dvd_iff_mod_eq_zero.1 ⟨k,hk⟩))
        · by_cases hc : k < n.sqrt+1
          · have hdvk : k ∣ n := ⟨d, hk.trans (Nat.mul_comm d k)⟩
            exact False.elim (htest ⟨k,hc⟩ hk2 (Nat.dvd_iff_mod_eq_zero.1 hdvk))
          · have hh := Nat.mul_le_mul
                (show n.sqrt+1 ≤ d by omega) (show n.sqrt+1 ≤ k by omega)
            rw [← hk] at hh
            have hn := Nat.lt_succ_sqrt n
            change n < (n.sqrt+1)*(n.sqrt+1) at hn
            omega
  · rintro ⟨h2,hall⟩
    refine ⟨h2, ?_⟩
    intro d hd he
    have hdvd := Nat.dvd_iff_mod_eq_zero.2 he
    have hh := Nat.mul_le_mul
      (show d.val ≤ n.sqrt by omega) (show d.val ≤ n.sqrt by omega)
    have hsq := Nat.sqrt_le n
    have hstrong := Nat.mul_le_mul hd (show d.val ≤ d.val by omega)
    have hlt : d.val < n := by omega
    rcases hall d.val hdvd with h | h <;> omega

def primorialBelow : Nat → Nat
  | 0 => 1
  | p+1 => if Prime p then p * primorialBelow p else primorialBelow p

theorem prime_dvd_primorial (q p : Nat) (h : q < p) (hq : Prime q) : q ∣ primorialBelow p := by
  induction p with
  | zero => omega
  | succ p ih =>
    by_cases he : q=p
    · subst q
      rw [primorialBelow, if_pos hq]
      exact ⟨primorialBelow p, rfl⟩
    · have hlt : q<p := by omega
      have hp := ih hlt
      rw [primorialBelow]
      split
      · exact Nat.dvd_mul_left_of_dvd hp p
      · exact hp

/-- The finite interval above a specified least missing prime. -/
def Certificate (n p d : Nat) : Prop :=
  Prime p ∧ ¬ p ∣ n ∧ p < d ∧ d ∣ n ∧
  (∀ j : Fin (d-p-1), ¬ (p+j.val+1) ∣ n)

instance (n p d : Nat) : Decidable (Certificate n p d) := by unfold Certificate; infer_instance

def FirstDivisor (n p d : Nat) : Prop :=
  Prime p ∧ ¬ p ∣ n ∧ (∀ q < p, Prime q → q ∣ n) ∧
  p<d ∧ d∣n ∧ (∀ k, p<k → k<d → ¬k∣n)

theorem ofCertificate {n p d : Nat} (h : Certificate n p d)
    (hdiv : primorialBelow p ∣ n) : FirstDivisor n p d := by
  rcases h with ⟨hp,hnot,hpd,hd,htable⟩
  refine ⟨hp,hnot,?_,hpd,hd,?_⟩
  · intro q hq hpq
    exact Nat.dvd_trans (prime_dvd_primorial q p hq hpq) hdiv
  · intro k hk hkd
    let j : Fin (d-p-1) := ⟨k-p-1, by omega⟩
    have he : p+j.val+1=k := by dsimp [j]; omega
    simpa only [he] using htable j

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem candidate_cert : Certificate (7*primorialBelow 239) 239 245 := by decide +kernel

theorem candidate :
    FirstDivisor (7*primorialBelow 239) 239 245 ∧ 245%239=6 := by
  exact ⟨ofCertificate candidate_cert (Nat.dvd_mul_left _ _), rfl⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem other_cert : Certificate (primorialBelow 2347) 2347 2353 := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem other_nonmultiple : ¬ (7 * primorialBelow 239) ∣ primorialBelow 2347 := by decide +kernel

theorem other :
    FirstDivisor (primorialBelow 2347) 2347 2353 ∧ 2353%2347=6 ∧
      ¬ (7*primorialBelow 239) ∣ primorialBelow 2347 :=
  ⟨ofCertificate other_cert (Nat.dvd_refl _), rfl, other_nonmultiple⟩

private theorem coprime_prime {q n : Nat} (hq : Prime q) (h : ¬q ∣ n) :
    q.Coprime n := by
  rcases (prime_iff_divisors q).1 hq with ⟨_,hp⟩
  change q.gcd n = 1
  rcases hp _ (Nat.gcd_dvd_left q n) with h1|h2
  · exact h1
  · exact False.elim (h (h2 ▸ Nat.gcd_dvd_right q n))

private theorem prime_of_dvd_prime {q v : Nat} (hq : Prime q) (hv : Prime v) (h : q ∣ v) :
    q=v := by
  rcases (prime_iff_divisors v).1 hv |>.2 _ h with h1|h2
  · have hq2 := hq.1
    omega
  · exact h2

private theorem prime_dvd_mul {q x y : Nat} (hq : Prime q) (h : q ∣ x*y) :
    q∣x ∨ q∣y := by
  by_cases hx : q∣x
  · exact Or.inl hx
  · exact Or.inr ((coprime_prime hq hx).dvd_of_dvd_mul_left h)

private theorem bound_support {q p : Nat} (hq : Prime q) (h : q ∣ primorialBelow p) :
    q < p := by
  induction p with
  | zero =>
    have h1 := Nat.dvd_one.1 h
    have hq2 := hq.1
    omega
  | succ p ih =>
    rw [primorialBelow] at h
    split at h
    next hp =>
      rcases prime_dvd_mul hq h with h1|h2
      · have hs := prime_of_dvd_prime hq hp h1
        omega
      · have hh := ih h2
        omega
    next _ =>
      have hh := ih h
      omega

private theorem primorial_dvd_if {p n : Nat}
    (h : ∀ q < p, Prime q → q∣n) : primorialBelow p ∣ n := by
  induction p with
  | zero => exact Nat.one_dvd n
  | succ p ih =>
    rw [primorialBelow]
    have hprev := ih (fun q hq hqprime => h q (by omega) hqprime)
    split
    next hp =>
      have hnot : ¬ p ∣ primorialBelow p := fun hd => (Nat.lt_irrefl p) (bound_support hp hd)
      exact (coprime_prime hp hnot).mul_dvd_of_dvd_of_dvd (h p (by omega) hp) hprev
    next _ => exact hprev

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem small_prime_table :
    ∀ p : Fin 239, 7 ≤ p.val → Prime p.val →
      ∃ j : Fin 5, (p.val+j.val+1) ∣ primorialBelow p.val := by decide +kernel

private theorem h246 : 246 ∣ primorialBelow 239 := by decide +kernel

private theorem lcm_candidate :
    Nat.lcm (primorialBelow 239) 245 = 7*primorialBelow 239 := by decide +kernel

private theorem next_big :
    7*primorialBelow 239 ≤ primorialBelow 240 := by decide +kernel

theorem minimum {n p d : Nat} (hn : 0 < n) (ht : FirstDivisor n p d)
    (hr : d%p=6) : 7*primorialBelow 239 ≤ n := by
  rcases ht with ⟨hp, hpnot, hpbelow, hpd, hd, hmin⟩
  have pp : primorialBelow p ∣ n := primorial_dvd_if hpbelow
  have h6 : 6 < p := by
    have hh := Nat.mod_lt d (show 0 < p by have hh := hp.1; omega)
    omega
  by_cases h : p < 239
  · obtain ⟨j,hj⟩ := small_prime_table ⟨p,h⟩ (by change 7 ≤ p; omega) hp
    have jd : p+j.val+1 ∣ n := Nat.dvd_trans hj pp
    have he : p+j.val+1 < d := by
      apply Classical.byContradiction
      intro hyp
      have hdlim : d ≤ p+5 := by have hh := j.isLt; omega
      have heq : p+(d-p)=d := by omega
      have hmod : d%p=d-p := by
        calc
          d%p=(p+(d-p))%p := by rw [heq]
          _=(d-p)%p := Nat.add_mod_left _ _
          _=d-p := Nat.mod_eq_of_lt (by omega)
      omega
    exact False.elim (hmin _ (by omega) he jd)
  · by_cases heq : p=239
    · subst p
      have hh : 246∣n := Nat.dvd_trans h246 pp
      have hle : d≤246 := by
        apply Classical.byContradiction
        intro hh2
        exact hmin 246 (by decide) (by omega) hh
      have he : d=245 := by omega
      subst d
      have hl := Nat.lcm_dvd pp hd
      rw [lcm_candidate] at hl
      exact Nat.le_of_dvd hn hl
    · have hpbig : 239 < p := by omega
      have hh : primorialBelow 240 ∣ n :=
        primorial_dvd_if (fun q hq hqp => hpbelow q (by omega) hqp)
      exact Nat.le_trans next_big (Nat.le_of_dvd hn hh)

theorem square_not_primorial (p : Nat) : ¬ 49 ∣ primorialBelow p := by
  induction p with
  | zero => decide
  | succ p ih =>
    intro h
    rw [primorialBelow] at h
    split at h
    next hp =>
      by_cases he : p=7
      · subst p
        have hnot : ¬ 7 ∣ primorialBelow 7 := fun hd =>
          (Nat.lt_irrefl 7) (bound_support (by decide +kernel) hd)
        exact hnot (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<7)
          (show 7*7 ∣ 7*primorialBelow 7 from h))
      · have hp7 : ¬ p∣7 := fun hd => he (prime_of_dvd_prime hp (by decide +kernel) hd)
        have hc := (coprime_prime hp hp7).symm.pow_left 2
        exact ih (hc.dvd_of_dvd_mul_left h)
    next _ => exact ih h

private theorem candidate_square : 49 ∣ 7*primorialBelow 239 := by decide +kernel

theorem not_primorial (p : Nat) : 7*primorialBelow 239 ≠ primorialBelow p := by
  intro h
  exact square_not_primorial p (h ▸ candidate_square)

#print axioms A245690.minimum
#print axioms A245690.not_primorial
#print axioms A245690.candidate
#print axioms A245690.other
end A245690
