import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic

namespace A338444
def Admissible (n : Nat) : Prop := Odd n ∧ Squarefree n

/-- The odd subsequence rule; the four-term block bridge is a separate obligation. -/
structure OddGreedy (s : Nat → Nat) : Prop where
  admissible : ∀ i, Admissible (s i)
  injective : Function.Injective s
  neighbors : ∀ i, Nat.Coprime (s i) (s (i+1))
  minimal : ∀ i q, Admissible q → (∀ j ≤ i, s j ≠ q) →
    Nat.Coprime (s i) q → s (i+1) ≤ q

theorem eventually_ge (s : Nat → Nat) (hinj : Function.Injective s) (b : Nat) :
    ∃ T, ∀ i ≥ T, b ≤ s i := by
  induction b with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ b ih =>
    obtain ⟨T, hT⟩ := ih
    by_cases ex : ∃ j, s j=b
    · obtain ⟨j,hj⟩ := ex
      refine ⟨max T (j+1), ?_⟩
      intro i hi
      have ht := hT i (by omega)
      have hne : s i ≠ b := by
        intro he
        have := hinj (he.trans hj.symm)
        omega
      omega
    · refine ⟨T, ?_⟩
      intro i hi
      have ht := hT i hi
      have hne : s i ≠ b := fun h => ex ⟨i,h⟩
      omega

theorem prime_appears {s : Nat → Nat} (hs : OddGreedy s) (q : Nat)
    (hq : Nat.Prime q) (ho : Odd q) : ∃ i, s i=q := by
  by_contra h
  push_neg at h
  obtain ⟨T,hT⟩ := eventually_ge s hs.injective (q+1)
  have no : ∀ i ≥ T, ¬ Nat.Coprime (s i) q := by
    intro i hi hcop
    have hl := hs.minimal i q ⟨ho, hq.squarefree⟩ (fun j _ => h j) hcop
    have hbig := hT (i+1) (by omega)
    omega
  have hd (i : Nat) (hi : T ≤ i) : q ∣ s i := by
    by_contra hnd
    exact no i hi ((hq.coprime_iff_not_dvd.mpr hnd).symm)
  exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt (hd T le_rfl) (hd (T+1) (by omega))) (hs.neighbors T)

private def prefixBound (s : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => max (s n) (prefixBound s n)

private theorem le_prefix (s : Nat → Nat) (i T : Nat) (h : i<T) :
    s i ≤ prefixBound s T := by
  induction T with
  | zero => omega
  | succ T ih =>
    simp only [prefixBound]
    by_cases hi : i=T
    · subst i; exact Nat.le_max_left _ _
    · exact (ih (by omega)).trans (Nat.le_max_right _ _)

theorem odd_squarefree_appears {s : Nat → Nat} (hs : OddGreedy s) (n : Nat)
    (hn : Admissible n) : ∃ i, s i=n := by
  by_contra h
  push_neg at h
  obtain ⟨T,hT⟩ := eventually_ge s hs.injective (n+1)
  obtain ⟨q,hqB,hq⟩ := Nat.exists_infinite_primes (max (max (n+1) (prefixBound s T+1)) 3)
  have ho : Odd q := hq.odd_of_ne_two (by omega)
  obtain ⟨i,hi⟩ := prime_appears hs q hq ho
  have hTi : T ≤ i := by
    by_contra! ht
    have hh := le_prefix s i T ht
    omega
  have hcop : Nat.Coprime (s i) n := by
    rw [hi]
    apply hq.coprime_iff_not_dvd.mpr
    intro hd
    obtain ⟨k,hk⟩ := hn.1
    have hp : 0<n := by omega
    have hl := Nat.le_of_dvd hp hd
    omega
  have hnle := hs.minimal i n hn (fun j _ => h j) hcop
  have hngt := hT (i+1) (by omega)
  omega

/-- Expand the compressed odd stream in the block order (c,2c,2e,e). -/
def blocks (s : Nat → Nat) (n : Nat) : Nat :=
  match n%4 with
  | 0 => s (2*(n/4))
  | 1 => 2*s (2*(n/4))
  | 2 => 2*s (2*(n/4)+1)
  | _ => s (2*(n/4)+1)

theorem every_squarefree_appears_in_blocks {s : Nat → Nat}
    (hs : OddGreedy s) {n : Nat} (hn : Squarefree n) : ∃ j, blocks s j = n := by
  by_cases ho : Odd n
  · obtain ⟨i,hi⟩ := odd_squarefree_appears hs n ⟨ho,hn⟩
    by_cases he : i%2=0
    · refine ⟨4*(i/2), ?_⟩
      have h : 2*(i/2)=i := by omega
      have hh : (4*(i/2))/4=i/2 := by omega
      have hm : (4*(i/2))%4=0 := by omega
      simpa [blocks,hm,hh,h] using hi
    · refine ⟨4*(i/2)+3, ?_⟩
      have h : 2*(i/2)+1=i := by omega
      have hh : (4*(i/2)+3)/4=i/2 := by omega
      have hm : (4*(i/2)+3)%4=3 := by omega
      simpa [blocks,hm,hh,h] using hi
  · have he : n%2=0 := by simpa [Nat.odd_iff] using ho
    have hn2 : 2*(n/2)=n := by omega
    have hs2 : Squarefree (2*(n/2)) := hn2.symm ▸ hn
    have hc : Nat.Coprime 2 (n/2) := Nat.coprime_of_squarefree_mul hs2
    have hd : Odd (n/2) := by
      rw [Nat.odd_iff]
      by_contra hh
      have hm : (n/2)%2=0 := by omega
      exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) dvd_rfl
        (Nat.dvd_iff_mod_eq_zero.mpr hm)) hc
    obtain ⟨i,hi⟩ := odd_squarefree_appears hs (n/2) ⟨hd, hs2.of_mul_right⟩
    by_cases hi2 : i%2=0
    · refine ⟨4*(i/2)+1, ?_⟩
      have h : 2*(i/2)=i := by omega
      have hh : (4*(i/2)+1)/4=i/2 := by omega
      have hm : (4*(i/2)+1)%4=1 := by omega
      simp [blocks,hm,hh,h,hi,hn2]
    · refine ⟨4*(i/2)+2, ?_⟩
      have h : 2*(i/2)+1=i := by omega
      have hh : (4*(i/2)+2)/4=i/2 := by omega
      have hm : (4*(i/2)+2)%4=2 := by omega
      simp [blocks,hm,hh,h,hi,hn2]

#print axioms A338444.every_squarefree_appears_in_blocks
#print axioms A338444.prime_appears
#print axioms A338444.odd_squarefree_appears
end A338444

namespace A338444

private def Next (b : Nat) (H : List Nat) (q : Nat) : Prop :=
  Admissible q ∧ q ∉ H ∧ b.Coprime q

private theorem mem_le_sum (q : Nat) (l : List Nat) (hq : q ∈ l) : q ≤ l.sum := by
  induction l with
  | nil => simp at hq
  | cons a l ih =>
    rw [List.mem_cons] at hq
    rw [List.sum_cons]
    rcases hq with rfl | ht
    · omega
    · have := ih ht
      omega

private theorem next_exists (b : Nat) (hb : 0 < b) (H : List Nat) :
    ∃ q, Next b H q := by
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes (max 3 (max (b+1) (H.sum+1)))
  refine ⟨q,⟨hp.odd_of_ne_two (by omega),hp.squarefree⟩,?_,?_⟩
  · intro hM
    exact (by omega : ¬ q ≤ H.sum) (mem_le_sum q H hM)
  · apply (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hd
    have := Nat.le_of_dvd hb hd
    omega

noncomputable def chooseNext (b : Nat) (hb : 0 < b) (H : List Nat) : Nat :=
  by
    classical
    exact Nat.find (next_exists b hb H)

private theorem chooseNext_spec (b : Nat) (hb : 0 < b) (H : List Nat) :
    Next b H (chooseNext b hb H) := by
  classical
  exact Nat.find_spec (next_exists b hb H)

private theorem chooseNext_le (b : Nat) (hb : 0 < b) (H : List Nat)
    (q : Nat) (hq : Next b H q) : chooseNext b hb H ≤ q := by
  classical
  exact Nat.find_min' (next_exists b hb H) hq

noncomputable def chain : Nat → { b : Nat // Admissible b } × List Nat
  | 0 => (⟨1, by exact ⟨by decide, squarefree_one⟩⟩, [1])
  | i+1 =>
    let b := (chain i).1
    let l := (chain i).2
    have hb : 0 < b.val := Nat.pos_of_ne_zero b.property.2.ne_zero
    let q := chooseNext b.val hb l
    (⟨q,(chooseNext_spec b.val hb l).1⟩, q::l)

noncomputable def oddStream (i : Nat) := (chain i).1.val

private theorem mem_chain_iff (q i : Nat) :
    q ∈ (chain i).2 ↔ ∃ j ≤ i, oddStream j=q := by
  induction i with
  | zero => simp [chain,oddStream,eq_comm]
  | succ i ih =>
    rw [chain,List.mem_cons,ih]
    constructor
    · rintro (h|⟨j,hj,he⟩)
      · exact ⟨i+1,le_rfl,(by simpa [oddStream,chain,eq_comm] using h)⟩
      · exact ⟨j,by omega,he⟩
    · rintro ⟨j,hj,he⟩
      by_cases hj' : j=i+1
      · left; subst j; simpa [oddStream,chain,eq_comm] using he
      · exact Or.inr ⟨j,by omega,he⟩

private theorem next_step (i : Nat) : Next (oddStream i) (chain i).2 (oddStream (i+1)) := by
  exact chooseNext_spec _ (Nat.pos_of_ne_zero (chain i).1.property.2.ne_zero) _

theorem oddStream_greedy : OddGreedy oddStream := by
  refine ⟨fun i => (chain i).1.property, ?_, fun i => (next_step i).2.2, ?_⟩
  · intro i j he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h|h
    · cases j with
      | zero => omega
      | succ j => exact (next_step j).2.1 ((mem_chain_iff _ j).mpr ⟨i,by omega,he⟩)
    · cases i with
      | zero => omega
      | succ i => exact (next_step i).2.1 ((mem_chain_iff _ i).mpr ⟨j,by omega,he.symm⟩)
  · intro i q ha hnew hcop
    exact chooseNext_le _ (Nat.pos_of_ne_zero (chain i).1.property.2.ne_zero) _ _ ⟨ha,fun h => by
      obtain ⟨j,hj,he⟩ := (mem_chain_iff q i).mp h
      exact hnew j hj he,hcop⟩

theorem exact_odd_construction : ∀ n : Nat, Squarefree n → ∃ j, blocks oddStream j=n :=
  fun _ hn => every_squarefree_appears_in_blocks oddStream_greedy hn

#print axioms A338444.oddStream_greedy
#print axioms A338444.exact_odd_construction
end A338444

namespace A338444

def RunOK (a b x : Nat) : Prop := ∀ p : Nat, p.Prime → p ∣ b →
  (p ∣ x ↔ ¬ p ∣ a)

private theorem primewise_dvd {a x : Nat} (ha : Squarefree a) (hx : x≠0)
    (H : ∀ p : Nat, p.Prime → p∣a → p∣x) : a∣x := by
  have hset : a.primeFactors ⊆ x.primeFactors := by
    intro p hp
    have hh := Nat.mem_primeFactors.mp hp
    exact hh.1.mem_primeFactors (H p hh.1 hh.2.1) hx
  have h := (Nat.prod_primeFactors_dvd_iff hx).mpr hset
  rwa [Nat.prod_primeFactors_of_squarefree ha] at h

private theorem primewise_coprime {a x : Nat}
    (H : ∀ p : Nat, p.Prime → p∣a → ¬p∣x) : a.Coprime x := by
  by_contra hn
  let d := a.gcd x
  have hd : d≠1 := hn
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd
  exact H p hp (hpd.trans (Nat.gcd_dvd_left _ _)) (hpd.trans (Nat.gcd_dvd_right _ _))

private theorem no_prime_shared {a b p : Nat} (h : a.Coprime b)
    (hp : p.Prime) (ha : p∣a) : ¬p∣b :=
  fun hb => Nat.not_coprime_of_dvd_of_dvd hp.one_lt ha hb h

private theorem prime_odd_not_two_dvd {c p : Nat} (hc : Odd c) (hp : p.Prime)
    (h : p∣c) : ¬p∣2 := by
  intro h2
  have htwo : p=2 := ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp h2).symm
  subst p
  obtain ⟨i,hi⟩ := hc
  obtain ⟨j,hj⟩ := h
  omega

theorem boundary_eligibility {b x : Nat} :
    RunOK (2*b) b x ↔ b.Coprime x := by
  constructor
  · intro H
    apply primewise_coprime
    intro p hp hb hx
    exact ((H p hp hb).mp hx) (hb.trans (dvd_mul_left b 2))
  · intro H p hp hb
    have h₁ := no_prime_shared H hp hb
    have h₂ : p∣2*b := hb.trans (dvd_mul_left b 2)
    simp [h₁,h₂]

theorem second_eligibility {b c x : Nat} (hc : Squarefree c) (hx : x≠0)
    (hbc : b.Coprime c) : RunOK b c x ↔ c∣x := by
  constructor
  · intro H
    apply primewise_dvd hc hx
    intro p hp hpc
    exact (H p hp hpc).mpr (no_prime_shared hbc.symm hp hpc)
  · intro H p hp hpc
    simp [(hpc.trans H), no_prime_shared hbc.symm hp hpc]

theorem third_eligibility {c x : Nat} (hc : Odd c) :
    RunOK c (2*c) x ↔ 2∣x ∧ c.Coprime x := by
  have h2c : ¬2∣c := by
    obtain ⟨i,hi⟩ := hc
    rintro ⟨j,hj⟩
    omega
  constructor
  · intro H
    refine ⟨(H 2 Nat.prime_two (dvd_mul_right 2 c)).mpr h2c, ?_⟩
    apply primewise_coprime
    intro p hp hpc hpx
    exact (H p hp (hpc.trans (dvd_mul_left c 2))).mp hpx hpc
  · rintro ⟨hx,hcop⟩ p hp hpc
    rcases hp.dvd_mul.mp hpc with hh|hh
    · have h := (Nat.prime_two.dvd_iff_eq hp.ne_one).mp hh
      subst p
      simp [hx,h2c]
    · simp [hh,no_prime_shared hcop hp hh]

theorem fourth_eligibility {c e x : Nat} (hce : c.Coprime e) (he : Admissible e)
    (hx : x≠0) : RunOK (2*c) (2*e) x ↔ Odd x ∧ e∣x := by
  have hf (p : Nat) (hp : p.Prime) (hpe : p∣e) : ¬p∣2*c := by
    intro hh
    rcases hp.dvd_mul.mp hh with hh|hh
    · exact prime_odd_not_two_dvd he.1 hp hpe hh
    · exact no_prime_shared hce.symm hp hpe hh
  constructor
  · intro H
    have hn : ¬2∣x := by
      intro h
      exact (H 2 Nat.prime_two (dvd_mul_right 2 e)).mp h (dvd_mul_right 2 c)
    refine ⟨by
      rw [Nat.odd_iff]
      have hh : x%2≠0 := fun h => hn (Nat.dvd_iff_mod_eq_zero.mpr h)
      omega, primewise_dvd he.2 hx ?_⟩
    intro p hp hpe
    exact (H p hp (hpe.trans (dvd_mul_left e 2))).mpr (hf p hp hpe)
  · rintro ⟨ho,hd⟩ p hp hpe
    rcases hp.dvd_mul.mp hpe with h|h
    · have h' := (Nat.prime_two.dvd_iff_eq hp.ne_one).mp h
      subst p
      have hn : ¬2∣x := by obtain ⟨i,hi⟩ := ho; rintro ⟨j,hj⟩; omega
      simp [hn,dvd_mul_right 2 c]
    · simp [h.trans hd,hf p hp h]

#print axioms A338444.boundary_eligibility
#print axioms A338444.second_eligibility
#print axioms A338444.third_eligibility
#print axioms A338444.fourth_eligibility
end A338444

namespace A338444
def Fresh (H : Nat → Prop) (a b x : Nat) : Prop :=
  Squarefree x ∧ ¬H x ∧ RunOK a b x

def Mark (H : Nat → Prop) (q : Nat) : Nat → Prop := fun u => H u ∨ u=q

def Paired (H : Nat → Prop) : Prop :=
  ∀ s, Odd s → (H s ↔ H (2*s))

private theorem lift_two (s : Nat) (hs : Admissible s) : Squarefree (2*s) := by
  have hnd : ¬2∣s := by obtain ⟨i,hi⟩ := hs.1; rintro ⟨j,hj⟩; omega
  have hc := Nat.prime_two.coprime_iff_not_dvd.mpr hnd
  exact (Nat.squarefree_mul hc).mpr ⟨Nat.prime_two.squarefree,hs.2⟩

private theorem split_parity {x : Nat} (hx : Squarefree x) :
    Admissible x ∨ ∃ u, Admissible u ∧ x=2*u := by
  by_cases h : Odd x
  · exact Or.inl ⟨h,hx⟩
  · have hm : x%2=0 := by rw [Nat.odd_iff] at h; omega
    have he : x=2*(x/2) := by omega
    have hs : Squarefree (2*(x/2)) := he ▸ hx
    have hc := Nat.coprime_of_squarefree_mul hs
    have hodd : Odd (x/2) := by
      rw [Nat.odd_iff]
      by_contra! hn
      exact (Nat.prime_two.coprime_iff_not_dvd.mp hc) (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
    exact Or.inr ⟨x/2,⟨hodd,hs.of_mul_right⟩,he⟩

private theorem odd_coprime_two {s : Nat} (h : Odd s) : s.Coprime 2 := by
  apply (Nat.prime_two.coprime_iff_not_dvd.mpr ?_).symm
  obtain ⟨i,hi⟩ := h
  rintro ⟨j,hj⟩
  omega

theorem block_minima {H : Nat → Prop} {b c e : Nat}
    (pair : Paired H) (hb : Odd b) (hc : Admissible c) (he : Admissible e)
    (hbc : b.Coprime c) (hce : c.Coprime e)
    (nc : ¬ H c) (ne : ¬H e) (hne : e≠c)
    (lc : ∀ u, Admissible u → ¬H u → b.Coprime u → c≤u)
    (le : ∀ u, Admissible u → ¬H u → u≠c → c.Coprime u → e≤u) :
    (Fresh H (2*b) b c ∧ ∀ x, Fresh H (2*b) b x → c≤x) ∧
    (Fresh (Mark H c) b c (2*c) ∧ ∀ x, Fresh (Mark H c) b c x → 2*c≤x) ∧
    (Fresh (Mark (Mark H c) (2*c)) c (2*c) (2*e) ∧
      ∀ x, Fresh (Mark (Mark H c) (2*c)) c (2*c) x → 2*e≤x) ∧
    (Fresh (Mark (Mark (Mark H c) (2*c)) (2*e)) (2*c) (2*e) e ∧
      ∀ x, Fresh (Mark (Mark (Mark H c) (2*c)) (2*e)) (2*c) (2*e) x → e≤x) := by
  have cpos := Nat.pos_of_ne_zero hc.2.ne_zero
  have epos := Nat.pos_of_ne_zero he.2.ne_zero
  have hce' : ¬ H (2*e) := fun h => ne ((pair e he.1).mpr h)
  have hcc' : ¬ H (2*c) := fun h => nc ((pair c hc.1).mpr h)
  have nce : 2*e≠c := by
    obtain ⟨j,hj⟩ := hc.1
    omega
  have nec : e≠2*c := by
    obtain ⟨j,hj⟩ := he.1
    omega
  have hce2 : c.Coprime (2*e) := (odd_coprime_two hc.1).mul_right hce
  refine ⟨⟨⟨hc.2,nc,boundary_eligibility.mpr hbc⟩,?_⟩,
    ⟨⟨lift_two c hc, by simp [Mark,hcc',show 2*c≠c by omega],
      (second_eligibility hc.2 (by omega) hbc).mpr (dvd_mul_left c 2)⟩,?_⟩,
    ⟨⟨lift_two e he,by simp [Mark,hce',nce,show 2*e≠2*c by omega],
      (third_eligibility hc.1).mpr ⟨dvd_mul_right 2 e,hce2⟩⟩,?_⟩,
    ⟨⟨he.2,by simp [Mark,ne,hne,nec,show e≠2*e by omega],
      (fourth_eligibility hce he he.2.ne_zero).mpr ⟨he.1,dvd_rfl⟩⟩,?_⟩⟩
  · intro x hx
    have co := boundary_eligibility.mp hx.2.2
    rcases split_parity hx.1 with hh|⟨u,hu,rfl⟩
    · exact lc x hh hx.2.1 co
    · have hn : ¬H u := fun h => hx.2.1 ((pair u hu.1).mp h)
      have hco : b.Coprime u := co.coprime_dvd_right (dvd_mul_left u 2)
      have := lc u hu hn hco
      omega
  · intro x hx
    obtain ⟨k,hk⟩ := (second_eligibility hc.2 hx.1.ne_zero hbc).mp hx.2.2
    have hpos := Nat.pos_of_ne_zero hx.1.ne_zero
    have hne' : x≠c := fun h => hx.2.1 (Or.inr h)
    have : 2≤k := by
      by_contra! h
      interval_cases k <;> simp_all
    nlinarith
  · intro x hx
    obtain ⟨hd,co⟩ := (third_eligibility hc.1).mp hx.2.2
    rcases split_parity hx.1 with hh|⟨u,hu,rfl⟩
    · obtain ⟨i,hi⟩ := hh.1
      obtain ⟨j,hj⟩ := hd
      omega
    · have hn : ¬H u := fun h => hx.2.1 (Or.inl (Or.inl ((pair u hu.1).mp h)))
      have hu' : u≠c := fun eq => hx.2.1 (Or.inr (by rw [eq]))
      have hco : c.Coprime u := co.coprime_dvd_right (dvd_mul_left u 2)
      have := le u hu hn hu' hco
      omega
  · intro x hx
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hx.1.ne_zero)
      ((fourth_eligibility hce he hx.1.ne_zero).mp hx.2.2).2

#print axioms A338444.block_minima
end A338444

namespace A338444
def Seen (n x : Nat) : Prop := ∃ j<n, blocks oddStream j=x

private theorem boundary_seen (t x : Nat) :
    Seen (4*t) x ↔ ∃ i<2*t, oddStream i=x ∨ 2*oddStream i=x := by
  constructor
  · rintro ⟨j,hj,he⟩
    by_cases hh0 : j%4=0
    · exact ⟨2*(j/4),by omega,Or.inl (by simpa [blocks,hh0] using he)⟩
    by_cases hh1 : j%4=1
    · exact ⟨2*(j/4),by omega,Or.inr (by simpa [blocks,hh1] using he)⟩
    by_cases hh2 : j%4=2
    · exact ⟨2*(j/4)+1,by omega,Or.inr (by simpa [blocks,hh2] using he)⟩
    · have hh3 : j%4=3 := by omega
      exact ⟨2*(j/4)+1,by omega,Or.inl (by simpa [blocks,hh3] using he)⟩
  · rintro ⟨i,hi,h|h⟩
    · by_cases hh : i%2=0
      · refine ⟨4*(i/2),by omega,?_⟩
        have hq : (4*(i/2))/4=i/2 := by omega
        have hr : (4*(i/2))%4=0 := by omega
        simpa [blocks,hq,hr,show 2*(i/2)=i by omega] using h
      · refine ⟨4*(i/2)+3,by omega,?_⟩
        have hq : (4*(i/2)+3)/4=i/2 := by omega
        have hr : (4*(i/2)+3)%4=3 := by omega
        simpa [blocks,hq,hr,show 2*(i/2)+1=i by omega] using h
    · by_cases hh : i%2=0
      · refine ⟨4*(i/2)+1,by omega,?_⟩
        have hq : (4*(i/2)+1)/4=i/2 := by omega
        have hr : (4*(i/2)+1)%4=1 := by omega
        simpa [blocks,hq,hr,show 2*(i/2)=i by omega] using h
      · refine ⟨4*(i/2)+2,by omega,?_⟩
        have hq : (4*(i/2)+2)/4=i/2 := by omega
        have hr : (4*(i/2)+2)%4=2 := by omega
        simpa [blocks,hq,hr,show 2*(i/2)+1=i by omega] using h

private theorem odd_not_double {x q : Nat} (h : Odd x) : 2*q≠x := by
  obtain ⟨i,hi⟩ := h
  omega

private theorem odd_seen_iff (t x : Nat) (h : Odd x) :
    Seen (4*t) x ↔ ∃ i<2*t, oddStream i=x := by
  rw [boundary_seen]
  constructor
  · rintro ⟨i,hi,h'|h'⟩
    · exact ⟨i,hi,h'⟩
    · exact ((odd_not_double h) h').elim
  · rintro ⟨i,hi,h'⟩
    exact ⟨i,hi,Or.inl h'⟩

private theorem boundary_paired (t : Nat) : Paired (Seen (4*t)) := by
  intro x ho
  rw [odd_seen_iff t x ho,boundary_seen]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨i,hi,Or.inr (by rw [h])⟩
  · rintro ⟨i,hi,h|h⟩
    · exact ((odd_not_double (oddStream_greedy.admissible i).1) h.symm).elim
    · exact ⟨i,hi,by omega⟩

private theorem seen_step (n : Nat) : Seen (n+1)=Mark (Seen n) (blocks oddStream n) := by
  funext x
  apply propext
  constructor
  · rintro ⟨j,hj,he⟩
    by_cases hh : j=n
    · exact Or.inr (hh ▸ he.symm)
    · exact Or.inl ⟨j,by omega,he⟩
  · rintro (⟨j,hj,he⟩|he)
    · exact ⟨j,by omega,he⟩
    · exact ⟨n,by omega,he.symm⟩

theorem full_block_greedy (t : Nat) (ht : 0<t) :
    ∀ i, 4*t ≤ i → i < 4*t+4 →
      let a := blocks oddStream (i-2)
      let b := blocks oddStream (i-1)
      let x := blocks oddStream i
      Fresh (Seen i) a b x ∧ ∀ y, Fresh (Seen i) a b y → x≤y := by
  let b := oddStream (2*t-1)
  let c := oddStream (2*t)
  let e := oddStream (2*t+1)
  have hc := oddStream_greedy.admissible (2*t)
  have he := oddStream_greedy.admissible (2*t+1)
  have hb := (oddStream_greedy.admissible (2*t-1)).1
  have hbc : b.Coprime c := by
    have h := oddStream_greedy.neighbors (2*t-1)
    simpa [b,c,show 2*t-1+1=2*t by omega] using h
  have hce : c.Coprime e := oddStream_greedy.neighbors (2*t)
  have nc : ¬ Seen (4*t) c := by
    intro h
    obtain ⟨j,hj,heq⟩ := (odd_seen_iff t c hc.1).mp h
    have := oddStream_greedy.injective heq
    omega
  have ne : ¬ Seen (4*t) e := by
    intro h
    obtain ⟨j,hj,heq⟩ := (odd_seen_iff t e he.1).mp h
    have := oddStream_greedy.injective heq
    omega
  have hne : e≠c := fun hh => by
    have := oddStream_greedy.injective hh
    omega
  have lc (u : Nat) (hu : Admissible u) (hn : ¬ Seen (4*t) u) (h : b.Coprime u) : c≤u := by
    have hh := oddStream_greedy.minimal (2*t-1) u hu (fun j hj hje => hn ((odd_seen_iff t u hu.1).mpr ⟨j,by omega,hje⟩)) h
    simpa [c,show 2*t-1+1=2*t by omega] using hh
  have le (u : Nat) (hu : Admissible u) (hn : ¬ Seen (4*t) u) (huc : u≠c) (h : c.Coprime u) : e≤u := by
    apply oddStream_greedy.minimal (2*t) u hu ?_ h
    intro j hj hje
    by_cases hh : j=2*t
    · exact huc (hje.symm.trans (by rw [hh]))
    · exact hn ((odd_seen_iff t u hu.1).mpr ⟨j,by omega,hje⟩)
  obtain ⟨h0,h1,h2,h3⟩ := block_minima (boundary_paired t) hb hc he hbc hce nc ne hne lc le
  have hB0 : blocks oddStream (4*t)=c := by
    simp [blocks,c,show (4*t)%4=0 by omega,show (4*t)/4=t by omega]
  have hB1 : blocks oddStream (4*t+1)=2*c := by
    simp [blocks,c,show (4*t+1)%4=1 by omega,show (4*t+1)/4=t by omega]
  have hB2 : blocks oddStream (4*t+2)=2*e := by
    simp [blocks,e,show (4*t+2)%4=2 by omega,show (4*t+2)/4=t by omega]
  have hB3 : blocks oddStream (4*t+3)=e := by
    simp [blocks,e,show (4*t+3)%4=3 by omega,show (4*t+3)/4=t by omega]
  have hBp : blocks oddStream (4*t-1)=b := by
    simp [blocks,b,show (4*t-1)%4=3 by omega,show (4*t-1)/4=t-1 by omega,show 2*(t-1)+1=2*t-1 by omega]
  have hBpp : blocks oddStream (4*t-2)=2*b := by
    simp [blocks,b,show (4*t-2)%4=2 by omega,show (4*t-2)/4=t-1 by omega,show 2*(t-1)+1=2*t-1 by omega]
  intro i hi0 hi1
  obtain rfl | rfl | rfl | rfl : i=4*t ∨ i=4*t+1 ∨ i=4*t+2 ∨ i=4*t+3 := by omega
  · simpa only [hBpp,hBp,hB0] using h0
  · simpa only [show 4*t+1-2=4*t-1 by omega,show 4*t+1-1=4*t by omega,hBp,hB0,hB1,seen_step, hB0] using h1
  · simpa only [show 4*t+2-2=4*t by omega,show 4*t+2-1=4*t+1 by omega,hB0,hB1,hB2,seen_step,hB0,hB1] using h2
  · simpa only [show 4*t+3-2=4*t+1 by omega,show 4*t+3-1=4*t+2 by omega,hB1,hB2,hB3,seen_step,hB0,hB1,hB2] using h3

#print axioms A338444.full_block_greedy
end A338444

namespace A338444

theorem first_block : blocks oddStream 0=1 ∧ blocks oddStream 1=2 ∧
    blocks oddStream 2=6 ∧ blocks oddStream 3=3 := by
  have h0 : oddStream 0=1 := rfl
  have H := oddStream_greedy.minimal 0 3 (by exact ⟨by decide, (by decide : Nat.Prime 3).squarefree⟩)
    (fun j hj => by
      have hz : j = 0 := by omega
      subst j
      rw [h0]
      decide) (by rw [h0]; decide)
  change oddStream 1 ≤ 3 at H
  have hn := oddStream_greedy.injective.ne (by decide : 1 ≠ 0)
  have ho := (oddStream_greedy.admissible 1).1
  rw [h0] at hn
  obtain ⟨k,hk⟩ := ho
  have h1 : oddStream 1=3 := by omega
  simp [blocks,h0,h1]

theorem initial_greedy :
    (∀ x : Nat, Squarefree x → 1 ≤ x) ∧
    (∀ x : Nat, Squarefree x → x≠1 → 2 ≤ x) ∧
    (Fresh (Seen 2) 1 2 6 ∧ ∀ x, Fresh (Seen 2) 1 2 x → 6 ≤ x) ∧
    (Fresh (Seen 3) 2 6 3 ∧ ∀ x, Fresh (Seen 3) 2 6 x → 3 ≤ x) := by
  have ⟨h0,h1,h2,h3⟩ := first_block
  refine ⟨fun x hx => Nat.pos_of_ne_zero hx.ne_zero,
      fun x hx hn => by have := Nat.pos_of_ne_zero hx.ne_zero; omega, ?_, ?_⟩
  · have hc : (1:Nat).Coprime 2 := by decide
    have hs : Squarefree 6 := (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
      ⟨Nat.prime_two.squarefree, (by decide : Nat.Prime 3).squarefree⟩
    refine ⟨⟨hs, ?_, (second_eligibility Nat.prime_two.squarefree (by decide) hc).mpr (by decide)⟩,?_⟩
    · rintro ⟨j,hj,h⟩
      interval_cases j <;> simp_all
    · intro x hx
      have hpos := Nat.pos_of_ne_zero hx.1.ne_zero
      have he : 2∣x := (second_eligibility Nat.prime_two.squarefree hx.1.ne_zero hc).mp hx.2.2
      have hn : x≠2 := fun he => hx.2.1 ⟨1,by decide,h1.trans he.symm⟩
      have hn4 : x≠4 := fun he => by
        have hh : Squarefree (4 : Nat) := he ▸ hx.1
        exact (by decide : ¬ Nat.Coprime 2 2) (Nat.coprime_of_squarefree_mul hh)
      obtain ⟨n,hnn⟩ := he
      omega
  · have he : Admissible 3 := ⟨by decide,(by decide : Nat.Prime 3).squarefree⟩
    have hc : (1:Nat).Coprime 3 := by decide
    refine ⟨⟨he.2, ?_, ?_⟩,?_⟩
    · rintro ⟨j,hj,h⟩
      interval_cases j <;> simp_all
    · exact (fourth_eligibility (c:=1) hc he (by decide : (3:Nat)≠0)).mpr ⟨he.1,dvd_rfl⟩
    · intro x hx
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero hx.1.ne_zero)
        ((fourth_eligibility (c:=1) hc he hx.1.ne_zero).mp hx.2.2).2

theorem greedy_after_two (i : Nat) (hi : 2 ≤ i) :
    Fresh (Seen i) (blocks oddStream (i - 2)) (blocks oddStream (i - 1)) (blocks oddStream i) ∧
    ∀ y, Fresh (Seen i) (blocks oddStream (i - 2)) (blocks oddStream (i - 1)) y → blocks oddStream i≤y := by
  have ⟨h0,h1,h2,h3⟩ := first_block
  by_cases h : i / 4 = 0
  · have hh := initial_greedy
    obtain rfl | rfl : i = 2 ∨ i = 3 := by omega
    · simpa [h0,h1,h2] using hh.2.2.1
    · simpa [h1,h2,h3] using hh.2.2.2
  · exact full_block_greedy (i/4) (by omega) i (by omega) (by omega)

theorem permutation_certificate :
    Function.Injective (blocks oddStream) ∧ ∀ n, Squarefree n ↔ ∃ i, blocks oddStream i=n := by
  have ⟨h0,h1,_,_⟩ := first_block
  refine ⟨?_,?_⟩
  · intro i j he
    by_contra hh
    rcases lt_or_gt_of_ne hh with h|h
    · by_cases hj : 2 ≤ j
      · exact (greedy_after_two j hj).1.2.1 ⟨i,h,he⟩
      · have hi' : i = 0 := by omega
        have hj' : j = 1 := by omega
        subst i j
        omega
    · by_cases hi : 2 ≤ i
      · exact (greedy_after_two i hi).1.2.1 ⟨j,h,he.symm⟩
      · have hj' : j = 0 := by omega
        have hi' : i = 1 := by omega
        subst i j
        omega
  · intro n
    refine ⟨exact_odd_construction n,?_⟩
    rintro ⟨i,rfl⟩
    by_cases hi : 2 ≤ i
    · exact (greedy_after_two i hi).1.1
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · rw [h0]; exact squarefree_one
      · rw [h1]; exact Nat.prime_two.squarefree

#print axioms A338444.first_block
#print axioms A338444.greedy_after_two
#print axioms A338444.permutation_certificate
end A338444

namespace A338444
def ExactTwoRuns (s : Nat → Nat) : Prop :=
  (∀ p, p.Prime → p ∣ s 0 → p ∣ s 1) ∧
  ∀ i, 2 ≤ i → RunOK (s (i-2)) (s (i-1)) (s i)

theorem exact_two_runs : ExactTwoRuns (blocks oddStream) := by
  refine ⟨?_,fun i hi => (greedy_after_two i hi).1.2.2⟩
  intro p hp hd
  have hx := first_block.1
  rw [hx] at hd
  exact (hp.ne_one (Nat.dvd_one.mp hd)).elim

theorem lexicographic_certificate (s : Nat → Nat) (hs : ExactTwoRuns s)
    (sf : ∀ n, Squarefree (s n)) (inj : Function.Injective s)
    (i : Nat) (hp : ∀ j < i, s j = blocks oddStream j) :
    blocks oddStream i ≤ s i := by
  have ⟨h0,h1,_,_⟩ := first_block
  by_cases hi : 2 ≤ i
  · apply (greedy_after_two i hi).2
    refine ⟨sf i, ?_,?_⟩
    · rintro ⟨j,hj,he⟩
      have hh := inj ((hp j hj).trans he)
      omega
    · rw [← hp _ (by omega : i - 2 < i),← hp _ (by omega : i - 1 < i)]
      exact hs.2 i hi
  · obtain rfl | rfl : i=0 ∨ i=1 := by omega
    · rw [h0]
      exact initial_greedy.1 _ (sf 0)
    · rw [h1]
      apply initial_greedy.2.1 _ (sf 1)
      intro h
      have h' : s 0=1 := (hp 0 (by decide)).trans h0
      have := inj (h.trans h'.symm)
      omega

#print axioms A338444.exact_two_runs
#print axioms A338444.lexicographic_certificate
end A338444
