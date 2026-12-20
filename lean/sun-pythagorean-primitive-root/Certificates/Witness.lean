import Lemmas.Algebra

namespace Sun

def mpow (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, n =>
    if n=0 then 1 else
      let x := mpow p a f (n/2)
      (x*x*(if n%2=0 then 1 else a))%p

theorem mpow_ok (p a f n : ℕ) (h : n < 2^f) :
    (↑(mpow p a f n) : ZMod p) = (a : ZMod p)^n := by
  induction f generalizing n with
  | zero =>
    have : n = 0 := by rw [pow_zero] at h; omega
    simp [this,mpow]
  | succ f ih =>
    rw [pow_succ] at h
    rw [mpow]
    split
    · next eq => simp [eq]
    · rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ih (n/2) (by omega)]
      split
      · next e =>
        rw [Nat.cast_one, mul_one, ← pow_add]
        congr 1
        omega
      · next e =>
        rw [← pow_add, ← pow_succ]
        congr 1
        omega

def checkWitness (p a b c : ℕ) (qs : List ℕ) : Bool :=
  decide (p < 2^40 ∧ 0 < a ∧ a < b ∧ b < c ∧ c < p ∧ a^2+b^2=c^2 ∧
    2 ∣ a*b ∧ (a*b/2)%p ≠ 0 ∧ qs.prod = p-1) &&
  qs.all fun q => decide q.Prime && mpow p (a*b/2) 40 ((p-1)/q) % p != 1

private theorem covers {q : ℕ} (pr : q.Prime) (qs : List ℕ)
    (allp : ∀ x ∈ qs, Nat.Prime x) (dvd : q ∣ qs.prod) : q ∈ qs := by
  induction qs with
  | nil => exact (pr.not_dvd_one (by simpa using dvd)).elim
  | cons x xs ih =>
    rw [List.prod_cons] at dvd
    rcases pr.dvd_mul.mp dvd with hx|hx
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq pr (allp x (by simp))).mp hx))
    · exact List.mem_cons.mpr (.inr (ih (fun i hi => allp i (by simp [hi])) hx))

theorem check_sound {p a b c : ℕ} {qs : List ℕ} [Fact p.Prime] (hp : 7 < p)
    (ok : checkWitness p a b c qs = true) : Target p := by
  simp only [checkWitness,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,bne_iff_ne] at ok
  obtain ⟨⟨up,ha,ab,bc,cp,py,ev,nz,prod⟩,tests⟩ := ok
  refine ⟨a,b,c,ha,ab,bc,cp,py,ev,?_⟩
  have unit : (↑(a*b/2) : ZMod p)^(p-1) = 1 := by
    apply fermat
    exact fun h => nz (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_zmod_eq_zero_iff_dvd _ p).mp h))
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega : 0 < p-1) unit
  intro q pr dvd
  have mem := covers pr qs (fun i hi => (tests i hi).1) (by rw [prod]; exact dvd)
  intro eq
  apply (tests q mem).2
  rw [← mpow_ok p (a*b/2) 40 _ ((Nat.div_le_self _ _).trans_lt (by omega))] at eq
  rw [← Nat.cast_one (R := ZMod p)] at eq
  have h := (ZMod.eq_iff_modEq_nat p).mp eq
  exact Eq.trans h (Nat.mod_eq_of_lt (by omega : 1 < p))

def HasCertificate (p : ℕ) := ∃ a b c qs, checkWitness p a b c qs = true

end Sun
