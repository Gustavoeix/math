import Std.Tactic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Dedup

namespace A386577Family

def P : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => P n k + P n (k + 1)

def boost : List Nat → List Nat
  | [] => []
  | x :: xs => (x + 1) :: xs

def pcs : Nat → Nat → List (List Nat)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | _ + 1, 0 => []
  | n + 1, k + 1 =>
      (pcs n k).map (fun x => 1 :: x) ++ (pcs n (k + 1)).map boost

theorem pcs_length (n k : Nat) : (pcs n k).length = P n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih => cases k <;> simp [pcs, P, ih]

theorem P_zero_right (n : Nat) : P (n + 1) 0 = 0 := by rfl

theorem P_strict (a : Nat) (h : 10 ≤ a) :
    P a 1 = 1 ∧ 2 * P a 1 ≤ P a 2 ∧ 2 * P a 2 ≤ P a 3 ∧ 2 * P a 3 < P a 4 := by
  have eq : a = (a-10) + 10 := by omega
  rw [eq]
  induction (a-10) with
  | zero => decide
  | succ b ih =>
    have h1 : P (b+10) 0 = 0 := rfl
    have j1 : P (b+1+10) 1 = P (b+10) 0 + P (b+10) 1 := rfl
    have j2 : P (b+1+10) 2 = P (b+10) 1 + P (b+10) 2 := rfl
    have j3 : P (b+1+10) 3 = P (b+10) 2 + P (b+10) 3 := rfl
    have j4 : P (b+1+10) 4 = P (b+10) 3 + P (b+10) 4 := rfl
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih
    omega

abbrev Gap := Nat × Nat × Nat × Nat
def G1 (g : Gap) := g.1
def G2 (g : Gap) := g.2.1
def G3 (g : Gap) := g.2.2.1
def G4 (g : Gap) := g.2.2.2
def enc (g : Gap) : List Bool :=
  List.replicate (G1 g) false ++ (true ::
  (List.replicate (G2 g) false ++ (true ::
  (List.replicate (G3 g) false ++ (true ::
  List.replicate (G4 g) false)))))

def peel : List Bool → Nat × List Bool
  | false :: w =>
    let p := peel w
    (p.1+1,p.2)
  | w => (0,w)

theorem peel_replicate (n : Nat) (w : List Bool) :
    peel (List.replicate n false ++ (true :: w)) = (n,true :: w) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, peel, ih]

theorem enc_inj {g j : Gap} (h : enc g = enc j) : g = j := by
  rcases g with ⟨a,b,c,d⟩
  rcases j with ⟨u,v,w,z⟩
  simp only [enc,G1,G2,G3,G4] at h
  have h1 := congrArg peel h
  rw [peel_replicate, peel_replicate] at h1
  have h2 := congrArg peel ((Prod.mk.inj h1).2 |> List.cons.inj |> And.right)
  rw [peel_replicate, peel_replicate] at h2
  have h3 := congrArg peel ((Prod.mk.inj h2).2 |> List.cons.inj |> And.right)
  rw [peel_replicate, peel_replicate] at h3
  have he := congrArg List.length ((Prod.mk.inj h3).2 |> List.cons.inj |> And.right)
  simp only [List.length_replicate] at he
  simp only [(Prod.mk.inj h1).1, (Prod.mk.inj h2).1, (Prod.mk.inj h3).1, he]


theorem first_true (w : List Bool) (h : w.count true > 0) :
    ∃ (n : Nat) (t : List Bool), w = List.replicate n false ++ (true :: t) := by
  induction w with
  | nil => simp at h
  | cons b t ih =>
    cases b with
    | true => exact ⟨0,t,rfl⟩
    | false =>
      have h' : t.count true > 0 := by simpa using h
      obtain ⟨n,u,he⟩ := ih h'
      exact ⟨n+1,u,by rw [he]; rfl⟩

theorem only_false (w : List Bool) (h : w.count true = 0) :
    ∃ n, w = List.replicate n false := by
  induction w with
  | nil => exact ⟨0,rfl⟩
  | cons b t ih =>
    cases b with
    | true => simp at h
    | false =>
      have h' : t.count true = 0 := by simpa using h
      obtain ⟨n,he⟩ := ih h'
      exact ⟨n+1,by rw [he]; rfl⟩

theorem from_word {w : List Bool} (h : w.count true = 3) :
    ∃ g, enc g = w := by
  obtain ⟨a,w1,rfl⟩ := first_true w (by omega)
  have h1 : w1.count true = 2 := by simp [List.count_replicate] at h; omega
  obtain ⟨b,w2,rfl⟩ := first_true w1 (by omega)
  have h2 : w2.count true = 1 := by simp [List.count_replicate] at h1; omega
  obtain ⟨c,w3,rfl⟩ := first_true w2 (by omega)
  have h3 : w3.count true = 0 := by simp [List.count_replicate] at h2; omega
  obtain ⟨d,rfl⟩ := only_false w3 h3
  exact ⟨(a,b,c,d),rfl⟩

theorem enc_true (g : Gap) : (enc g).count true = 3 := by
  simp [enc, List.count_replicate]

def gapSum (g : Gap) := G1 g + G2 g + G3 g + G4 g

theorem enc_length (g : Gap) : (enc g).length = gapSum g + 3 := by
  simp [enc, gapSum]
  omega

def changed (x y : Bool) : Nat := if x = y then 0 else 1
def changesFrom (x : Bool) : List Bool → Nat
  | [] => 0
  | y::w => changed x y + changesFrom y w
def changes : List Bool → Nat
  | [] => 0
  | x::w => changesFrom x w

def equaled (x y : Bool) : Nat := if x = y then 1 else 0
def adjacentFrom (x : Bool) : List Bool → Nat
  | [] => 0
  | y::w => equaled x y + adjacentFrom y w
def adjacent : List Bool → Nat
  | [] => 0
  | x::w => adjacentFrom x w

theorem changes_adjacent_from (b : Bool) (w : List Bool) :
    changesFrom b w + adjacentFrom b w = w.length := by
  induction w generalizing b with
  | nil => rfl
  | cons c t ih =>
    simp only [changesFrom, adjacentFrom, List.length_cons]
    have hb : changed b c + equaled b c = 1 := by cases b <;> cases c <;> rfl
    have ht := ih c
    omega

theorem changes_adjacent (w : List Bool) :
    changes w + adjacent w + 1 = w.length ∨ w = [] := by
  cases w with
  | nil => exact Or.inr rfl
  | cons b w => exact Or.inl (congrArg (fun n : Nat => n+1) (changes_adjacent_from b w))

def pos (n : Nat) : Nat := if n = 0 then 0 else 1
def gapTransitions (g : Gap) := pos (G1 g) + 2 * pos (G2 g) + 2 * pos (G3 g) + pos (G4 g)

private theorem fromFalse_tail (n : Nat) :
    changesFrom false (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, changesFrom, changed, ih]

private theorem fromTrue_tail (n : Nat) :
    changesFrom true (List.replicate n false) = pos n := by
  cases n with
  | zero => rfl
  | succ n => simp [List.replicate_succ, changesFrom, changed, pos, fromFalse_tail]

private theorem fromFalse_block (n : Nat) (w : List Bool) :
    changesFrom false (List.replicate n false ++ (true::w)) = 1 + changesFrom true w := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, changesFrom, changed] using ih

private theorem fromTrue_block (n : Nat) (w : List Bool) :
    changesFrom true (List.replicate n false ++ (true::w)) = 2 * pos n + changesFrom true w := by
  cases n with
  | zero => simp [changesFrom, changed, pos]
  | succ n => simp [List.replicate_succ, changesFrom, changed, pos, fromFalse_block]; omega

private theorem changes_block (n : Nat) (w : List Bool) :
    changes (List.replicate n false ++ (true::w)) = pos n + changesFrom true w := by
  cases n with
  | zero => simp [changes, pos]
  | succ n => simp [List.replicate_succ, changes, pos, fromFalse_block]

theorem enc_transitions (g : Gap) : changes (enc g) = gapTransitions g := by
  simp only [enc, gapTransitions, changes_block, fromTrue_block, fromTrue_tail]
  omega

theorem enc_adjacent_eq (g : Gap) : adjacent (enc g) + gapTransitions g = gapSum g + 2 := by
  rcases changes_adjacent (enc g) with h | h
  · rw [enc_transitions, enc_length] at h
    omega
  · have h2 := enc_true g
    simp [h] at h2


def Positive : List Nat → Prop
  | [] => True
  | x::xs => 0 < x ∧ Positive xs

private theorem nodup_map_on {α β : Type} {xs : List α} {f : α → β}
    (hd : xs.Nodup)
    (hf : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hd.2 ?_⟩
    · intro hm
      obtain ⟨y,hy,e⟩ := List.mem_map.mp hm
      exact hd.1 (hf y (List.mem_cons_of_mem _ hy) x (by simp) e ▸ hy)
    · intro y hy z hz eq
      exact hf y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz) eq

theorem pcs_mem (n k : Nat) (xs : List Nat) :
    xs ∈ pcs n k ↔ xs.length = k ∧ xs.sum = n ∧ Positive xs := by
  induction n generalizing k xs with
  | zero =>
    cases k with
    | zero => cases xs <;> simp [pcs,Positive]
    | succ k =>
      cases xs with
      | nil => simp [pcs]
      | cons x ys =>
        simp only [pcs,List.not_mem_nil,false_iff,not_and,List.length_cons,List.sum_cons,Positive]
        intro _ h h'
        omega
  | succ n ih =>
    cases k with
    | zero => cases xs <;> simp [pcs]
    | succ k =>
      rw [pcs,List.mem_append,List.mem_map,List.mem_map]
      constructor
      · rintro (⟨ys,hy,rfl⟩ | ⟨ys,hy,rfl⟩)
        · rcases (ih _ _).mp hy with ⟨hl,hs,hp⟩
          simp [Positive,hl,hs,hp,Nat.add_comm]
        · rcases (ih _ _).mp hy with ⟨hl,hs,hp⟩
          cases ys with
          | nil => simp at hl
          | cons y ys =>
            simp only [List.length_cons,List.sum_cons,Positive,boost] at *
            obtain ⟨hp0,hp1⟩ := hp
            exact ⟨hl,by omega,by omega,hp1⟩
      · intro h
        cases xs with
        | nil => simp at h
        | cons x ys =>
          simp only [List.length_cons,List.sum_cons,Positive] at h
          rcases h with ⟨hl,hs,hp,hps⟩
          by_cases hx : x = 1
          · left
            exact ⟨ys,(ih _ _).mpr ⟨by omega,by omega,hps⟩,by simp [hx]⟩
          · right
            exact ⟨(x-1)::ys, (ih _ _).mpr ⟨
                by simp; omega, by simp; omega, by simp [Positive, hps]; omega⟩,
              by simp [boost]; omega⟩

theorem pcs_nodup (n k : Nat) : (pcs n k).Nodup := by
  induction n generalizing k with
  | zero => cases k <;> simp [pcs]
  | succ n ih =>
    cases k with
    | zero => simp [pcs]
    | succ k =>
      rw [pcs,List.nodup_append]
      refine ⟨nodup_map_on (ih _) ?_, nodup_map_on (ih _) ?_, ?_⟩
      · intro x _ y _ h
        exact (List.cons.inj h).2
      · intro x hx y hy e
        have hx' := ((pcs_mem _ _ _).mp hx).1
        have hy' := ((pcs_mem _ _ _).mp hy).1
        cases x <;> cases y <;> simp [boost] at *
        rename_i a as b bs
        omega
      · intro x hx y hy e
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
        have vv := ((pcs_mem _ _ _).mp hv).2.2
        cases v <;> simp [boost,Positive] at *
        omega


def mask (xs : List Nat) : List Bool := xs.map (fun x => decide (0 < x))
def nz (xs : List Nat) : List Nat := xs.filter (fun x => decide (0 < x))

def fill : List Bool → List Nat → List Nat
  | [], _ => []
  | false :: ms, xs => 0 :: fill ms xs
  | true :: ms, [] => 0 :: fill ms []
  | true :: ms, x::xs => x :: fill ms xs

theorem fill_summary (ms : List Bool) (xs : List Nat)
    (hlen : xs.length = ms.count true) (hpos : Positive xs) :
    (fill ms xs).length = ms.length ∧ mask (fill ms xs) = ms ∧
      nz (fill ms xs) = xs ∧ (fill ms xs).sum = xs.sum := by
  induction ms generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨rfl,rfl,rfl,rfl⟩
    | cons x xs => simp at hlen
  | cons b ms ih =>
    cases b with
    | false =>
      have h' : xs.length = ms.count true := by simpa using hlen
      obtain ⟨ha,hb,hc,hd⟩ := ih xs h' hpos
      simp [fill,mask,nz,ha,hd,show (fill ms xs).map (fun x => decide (0 < x)) = ms from hb,
        show (fill ms xs).filter (fun x => decide (0 < x)) = xs from hc]
    | true =>
      cases xs with
      | nil => simp at hlen
      | cons x xs =>
        have hx : 0 < x := hpos.1
        have h' : xs.length = ms.count true := by simpa using hlen
        obtain ⟨ha,hb,hc,hd⟩ := ih xs h' hpos.2
        simp [fill,mask,nz,ha,hd,hx,show (fill ms xs).map (fun x => decide (0 < x)) = ms from hb,
          show (fill ms xs).filter (fun x => decide (0 < x)) = xs from hc]

theorem nz_summary (xs : List Nat) :
    (nz xs).length = (mask xs).count true ∧ Positive (nz xs) ∧
    (nz xs).sum = xs.sum ∧ fill (mask xs) (nz xs) = xs := by
  induction xs with
  | nil => exact ⟨rfl,True.intro,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨ha,hb,hc,hd⟩ := ih
    have ha' : (xs.filter fun x => decide (0 < x)).length =
        (xs.map fun x => decide (0 < x)).count true := ha
    have hb' : Positive (xs.filter fun x => decide (0 < x)) := hb
    have hc' : (xs.filter fun x => decide (0 < x)).sum = xs.sum := hc
    have hd' : fill (xs.map fun x => decide (0 < x))
        (xs.filter fun x => decide (0 < x)) = xs := hd
    by_cases h : 0 < x
    · simp [nz,mask,fill,Positive,h,ha',hb',hc',hd']
    · have hz : x = 0 := by omega
      subst x
      simp [nz,mask,fill,ha',hb',hc',hd']

def gapList (g : Gap) : List Nat := [G1 g,G2 g,G3 g,G4 g]
def toGap : List Nat → Gap
  | a::b::c::d::_ => (a,b,c,d)
  | _ => (0,0,0,0)

theorem toGap_gapList (g : Gap) : toGap (gapList g) = g := by
  rcases g with ⟨a,b,c,d⟩
  rfl

theorem gapList_toGap (xs : List Nat) (h : xs.length=4) :
    gapList (toGap xs) = xs := by
  rcases xs with _ | ⟨a,_|⟨b,_|⟨c,_|⟨d,xs⟩⟩⟩⟩ <;> simp at h
  subst xs
  rfl

theorem gapList_sum (g : Gap) : (gapList g).sum=gapSum g := by
  simp [gapList,gapSum]
  omega

def bucket (a : Nat) (ms : List Bool) : List Gap :=
  (pcs a (ms.count true)).map (fun xs => toGap (fill ms xs))

theorem bucket_length (a : Nat) (ms : List Bool) :
    (bucket a ms).length = P a (ms.count true) := by simp [bucket,pcs_length]

theorem bucket_mem (a : Nat) (ms : List Bool) (hm : ms.length=4) (g : Gap) :
    g ∈ bucket a ms ↔ gapSum g = a ∧ mask (gapList g) = ms := by
  rw [bucket,List.mem_map]
  constructor
  · rintro ⟨xs,hx,rfl⟩
    obtain ⟨hl,hs,hp⟩ := (pcs_mem _ _ _).mp hx
    obtain ⟨fl,fm,fn,fs⟩ := fill_summary _ _ hl hp
    have he := gapList_toGap (fill ms xs) (fl.trans hm)
    exact ⟨(gapList_sum _).symm.trans (congrArg List.sum he |>.trans (fs.trans hs)),
      (congrArg mask he).trans fm⟩
  · intro ⟨ha,hms⟩
    obtain ⟨hl,hp,hs,hf⟩ := nz_summary (gapList g)
    refine ⟨nz (gapList g),(pcs_mem _ _ _).mpr ⟨hl.trans (congrArg (List.count true) hms),
      hs.trans ((gapList_sum _).trans ha),hp⟩,?_⟩
    rw [← hms,hf,toGap_gapList]

theorem bucket_nodup {a : Nat} {ms : List Bool} (hm : ms.length=4) :
    (bucket a ms).Nodup := by
  apply nodup_map_on (pcs_nodup _ _)
  intro x hx y hy eq
  obtain ⟨hx1,hx2,hx3⟩ := (pcs_mem _ _ _).mp hx
  obtain ⟨hy1,hy2,hy3⟩ := (pcs_mem _ _ _).mp hy
  obtain ⟨x1,x2,x3,x4⟩ := fill_summary _ _ hx1 hx3
  obtain ⟨y1,y2,y3,y4⟩ := fill_summary _ _ hy1 hy3
  have he := congrArg gapList eq
  rw [gapList_toGap _ (x1.trans hm),gapList_toGap _ (y1.trans hm)] at he
  exact x3.symm.trans ((congrArg nz he).trans y3)


def masks (t : Nat) : List (List Bool) :=
  if t = 6 then [[true,true,true,true]]
  else if t = 5 then [[true,true,true,false],[false,true,true,true]]
  else if t = 4 then [[false,true,true,false],[true,true,false,true],[true,false,true,true]]
  else []

def Peaks (t : Nat) := t = 4 ∨ t = 5 ∨ t = 6

theorem masks_length {t : Nat} (ht : Peaks t) {ms : List Bool} (h : ms ∈ masks t) :
    ms.length = 4 := by
  rcases ht with rfl | rfl | rfl
  · simp [masks] at h
    rcases h with rfl | rfl | rfl <;> rfl
  · simp [masks] at h
    rcases h with rfl | rfl <;> rfl
  · simp [masks] at h
    subst ms
    rfl

theorem masks_nodup (t : Nat) (ht : Peaks t) : (masks t).Nodup := by
  rcases ht with rfl | rfl | rfl <;> decide

def bit (b : Bool) : Nat := if b then 1 else 0

theorem masks_table (t : Nat) (ht : Peaks t) (a b c d : Bool) :
    [a,b,c,d] ∈ masks t ↔ bit a + 2*bit b + 2*bit c + bit d = t := by
  rcases ht with rfl | rfl | rfl <;> cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem bit_pos (n : Nat) : bit (decide (0 < n)) = pos n := by
  cases n <;> simp [bit,pos]

theorem mask_matches (t : Nat) (ht : Peaks t) (g : Gap) :
    mask (gapList g) ∈ masks t ↔ gapTransitions g = t := by
  exact (masks_table t ht _ _ _ _).trans (by simp [bit_pos,gapTransitions])

def gaps (a t : Nat) : List Gap := (masks t).flatMap (bucket a)

theorem gaps_mem (a t : Nat) (ht : Peaks t) (g : Gap) :
    g ∈ gaps a t ↔ gapSum g = a ∧ gapTransitions g = t := by
  rw [gaps,List.mem_flatMap]
  constructor
  · rintro ⟨ms,hm,hg⟩
    obtain ⟨ha,hs⟩ := (bucket_mem a ms (masks_length ht hm) g).mp hg
    exact ⟨ha,(mask_matches t ht g).mp (hs.symm ▸ hm)⟩
  · intro ⟨ha,hg⟩
    have h := (mask_matches t ht g).mpr hg
    exact ⟨_,h,(bucket_mem a _ (masks_length ht h) g).mpr ⟨ha,rfl⟩⟩

private theorem flatMap_nd_on {α β : Type} {xs : List α} {f : α → List β}
    (hx : xs.Nodup) (hf : ∀ x ∈ xs, (f x).Nodup)
    (hd : ∀ x ∈ xs, ∀ y ∈ xs, ∀ z ∈ f x, z ∈ f y → x = y) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hx
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨hf x (by simp),ih hx.2 ?_ ?_,?_⟩
    · intro y hy
      exact hf y (List.mem_cons_of_mem _ hy)
    · intro y hy z hz w hw hz'
      exact hd y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz) w hw hz'
    · intro y hy z hz he
      subst z
      obtain ⟨u,hu,hu'⟩ := List.mem_flatMap.mp hz
      exact hx.1 (hd u (List.mem_cons_of_mem _ hu) x (by simp) y hu' hy ▸ hu)

theorem gaps_nodup (a t : Nat) (ht : Peaks t) :
    (gaps a t).Nodup := by
  apply flatMap_nd_on (masks_nodup t ht)
  · intro ms hms
    exact bucket_nodup (masks_length ht hms)
  · intro x hx y hy z hz hz'
    have a1 := ((bucket_mem a x (masks_length ht hx) z).mp hz).2
    have a2 := ((bucket_mem a y (masks_length ht hy) z).mp hz').2
    exact a1.symm.trans a2

theorem gaps6 (a : Nat) : (gaps a 6).length = P a 4 := by
  simp [gaps,masks,bucket_length]

theorem gaps5 (a : Nat) : (gaps a 5).length = 2 * P a 3 := by
  simp [gaps,masks,bucket_length,Nat.two_mul]

theorem gaps4 (a : Nat) : (gaps a 4).length = 2 * P a 3 + P a 2 := by
  simp [gaps,masks,bucket_length,Nat.two_mul]; omega

/-- Lists of all binary words of a given length. The two prefixes are kept
    in separate sublists to make disjointness explicit. -/
def words : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    (words n).map (false::·) ++ (words n).map (true::·)

theorem words_mem (n : Nat) (w : List Bool) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => cases w <;> simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words, ih]

theorem words_nodup (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.nodup_append]
    refine ⟨nodup_map_on ih ?_,nodup_map_on ih ?_,?_⟩
    · intro x _ y _ h
      exact (List.cons.inj h).2
    · intro x _ y _ h
      exact (List.cons.inj h).2
    · intro x hx y hy h
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
      cases (List.cons.inj h).1

def rowWords (a k : Nat) : List (List Bool) :=
  (words (a+3)).filter (fun w => (w.count true == 3) && (adjacent w == k))

def row (a k : Nat) : Nat := (rowWords a k).length

theorem rowWords_nodup (a k : Nat) : (rowWords a k).Nodup :=
  List.filter_sublist.nodup (words_nodup _)

theorem rowWords_mem (a k : Nat) (w : List Bool) :
    w ∈ rowWords a k ↔ w.length = a+3 ∧ w.count true=3 ∧ adjacent w=k := by
  simp [rowWords, words_mem]

theorem row_count (a k t : Nat) (ht : Peaks t) (hkt : k+t = a+2) :
    row a k = (gaps a t).length := by
  have hd : ((gaps a t).map enc).Nodup :=
    nodup_map_on (gaps_nodup a t ht) (fun _ _ _ _ => enc_inj)
  have hh : List.Perm (rowWords a k) ((gaps a t).map enc) := by
    apply (List.perm_ext_iff_of_nodup (rowWords_nodup a k) hd).mpr
    intro w
    rw [rowWords_mem,List.mem_map]
    constructor
    · intro ⟨hl,hcount,ha⟩
      obtain ⟨g,rfl⟩ := from_word hcount
      rw [enc_length] at hl
      have he := enc_adjacent_eq g
      refine ⟨g,(gaps_mem a t ht g).mpr ⟨by omega,by omega⟩,rfl⟩
    · rintro ⟨g,hg,rfl⟩
      obtain ⟨hs,htr⟩ := (gaps_mem a t ht g).mp hg
      have he := enc_adjacent_eq g
      exact ⟨by rw [enc_length,hs],enc_true g,by omega⟩
  unfold row
  simpa using hh.length_eq

def Unimodal (f : Nat → Nat) : Prop :=
  ∃ m, (∀ i, i < m → f i ≤ f (i + 1)) ∧
       (∀ i, m ≤ i → f (i + 1) ≤ f i)

theorem infinite_strict_valley (a : Nat) (ha : 10 ≤ a) :
    row a (a-3) < row a (a-4) ∧ row a (a-3) < row a (a-2) := by
  have r6 := row_count a (a-4) 6 (Or.inr (Or.inr rfl)) (by omega)
  have r5 := row_count a (a-3) 5 (Or.inr (Or.inl rfl)) (by omega)
  have r4 := row_count a (a-2) 4 (Or.inl rfl) (by omega)
  rw [gaps6] at r6
  rw [gaps5] at r5
  rw [gaps4] at r4
  obtain ⟨h1,h2,h3,h4⟩ := P_strict a ha
  have hp : 0 < P a 2 := by omega
  exact ⟨by omega,by omega⟩

theorem infinite_family_not_unimodal (a : Nat) (ha : 10 ≤ a) :
    ¬ Unimodal (row a) := by
  intro ⟨m,inc,dec⟩
  obtain ⟨hleft,hright⟩ := infinite_strict_valley a ha
  by_cases h : a-4 < m
  · have hcontra := inc (a-4) h
    have heq : (a-4)+1 = a-3 := by omega
    rw [heq] at hcontra
    omega
  · have hcontra := dec (a-3) (by omega)
    have heq : (a-3)+1 = a-2 := by omega
    rw [heq] at hcontra
    omega

#print axioms A386577Family.row_count
#print axioms A386577Family.infinite_family_not_unimodal

theorem P_one (n : Nat) : P (n+1) 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change P (n+1) 0 + P (n+1) 1 = 1
    rw [P_zero_right,ih]
  
theorem P_choose (n k : Nat) : P (n+1) (k+1) = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp [P]
  | succ n ih =>
    cases k with
    | zero => simp [P_one]
    | succ k =>
      change P (n+1) (k+1) + P (n+1) (k+2) = (n+1).choose (k+1)
      rw [Nat.choose_succ_succ,ih k,ih (k+1)]

theorem exact_paper_entries (a : Nat) (ha : 10 ≤ a) :
    row a (a-4) = (a-1).choose 3 ∧
    row a (a-3) = 2 * (a-1).choose 2 ∧
    row a (a-2) = 2 * (a-1).choose 2 + (a-1) := by
  have ha' : a-1+1 = a := by omega
  have c3 := P_choose (a-1) 3
  have c2 := P_choose (a-1) 2
  have c1 := P_choose (a-1) 1
  rw [ha'] at c3 c2 c1
  have e6 := row_count a (a-4) 6 (Or.inr (Or.inr rfl)) (by omega)
  have e5 := row_count a (a-3) 5 (Or.inr (Or.inl rfl)) (by omega)
  have e4 := row_count a (a-2) 4 (Or.inl rfl) (by omega)
  rw [gaps6,c3] at e6
  rw [gaps5,c2] at e5
  rw [gaps4,c2,c1,Nat.choose_one_right] at e4
  exact ⟨e6,e5,e4⟩

private theorem bool_count (w : List Bool) :
    w.count false + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp at * <;> omega

def template (a : Nat) : List Bool := List.replicate a false ++ List.replicate 3 true

theorem template_perm (a : Nat) (w : List Bool) :
    List.Perm w (template a) ↔ w.length = a+3 ∧ w.count true = 3 := by
  constructor
  · intro h
    exact ⟨h.length_eq.trans (by simp [template]), (h.count_eq true).trans (by simp [template,List.count_replicate])⟩
  · intro ⟨hl,hc⟩
    apply List.perm_iff_count.mpr
    intro b
    cases b
    · have hf := bool_count w
      simp [template]
      omega
    · simpa [template,List.count_replicate] using hc

def symbol (p q : Nat) (b : Bool) : Nat := if b then q else p
def unSymbol (q x : Nat) : Bool := decide (x=q)

theorem symbol_inj {p q : Nat} (hpq : p ≠ q) :
    Function.Injective (symbol p q) := by
  intro a b
  cases a <;> cases b <;> simp [symbol,hpq,Ne.symm hpq]

theorem unSymbol_symbol {p q : Nat} (hpq : p ≠ q) (b : Bool) :
    unSymbol q (symbol p q b) = b := by cases b <;> simp [unSymbol,symbol,hpq]

def natAdjacentFrom (x : Nat) : List Nat → Nat
  | [] => 0
  | y::w => (if x=y then 1 else 0) + natAdjacentFrom y w

def natAdjacent : List Nat → Nat
  | [] => 0
  | x::w => natAdjacentFrom x w

theorem adj_map_from {p q : Nat} (hpq : p ≠ q) (x : Bool) (w : List Bool) :
    natAdjacentFrom (symbol p q x) (w.map (symbol p q)) = adjacentFrom x w := by
  induction w generalizing x with
  | nil => rfl
  | cons y w ih =>
    simp only [List.map_cons,natAdjacentFrom,adjacentFrom,ih]
    cases x <;> cases y <;> simp [symbol,hpq,Ne.symm hpq,equaled]

theorem adj_map {p q : Nat} (hpq : p ≠ q) (w : List Bool) :
    natAdjacent (w.map (symbol p q)) = adjacent w := by
  cases w with
  | nil => rfl
  | cons x w => exact adj_map_from hpq x w

def primeRowWords (n k : Nat) : List (List Nat) :=
  (n.primeFactorsList.permutations.dedup).filter (fun w => natAdjacent w == k)

def primeRow (n k : Nat) : Nat := (primeRowWords n k).length

theorem primeRowWords_mem (n k : Nat) (w : List Nat) :
    w ∈ primeRowWords n k ↔ List.Perm w n.primeFactorsList ∧ natAdjacent w = k := by
  simp [primeRowWords,List.mem_permutations]

theorem factors_template {p q : Nat} (hp : p.Prime) (hq : q.Prime) (a : Nat) :
    List.Perm (p^a*q^3).primeFactorsList ((template a).map (symbol p q)) := by
  have h := Nat.perm_primeFactorsList_mul (pow_ne_zero a hp.ne_zero) (pow_ne_zero 3 hq.ne_zero)
  rw [hp.primeFactorsList_pow,hq.primeFactorsList_pow] at h
  simpa [template,symbol] using h

theorem primeRow_match {p q : Nat} (hp : p.Prime) (hq : q.Prime) (hpq : p≠q) (a k : Nat) :
    primeRow (p^a*q^3) k = row a k := by
  have ht := factors_template hp hq a
  have hn : (primeRowWords (p^a*q^3) k).Nodup :=
    List.filter_sublist.nodup (List.nodup_dedup _)
  have hd : ((rowWords a k).map (List.map (symbol p q))).Nodup :=
    nodup_map_on (rowWords_nodup a k) (fun _ _ _ _ eq => (List.map_injective_iff.mpr (symbol_inj hpq)) eq)
  have he : List.Perm (primeRowWords (p^a*q^3) k) ((rowWords a k).map (List.map (symbol p q))) := by
    apply (List.perm_ext_iff_of_nodup hn hd).mpr
    intro w
    rw [primeRowWords_mem,List.mem_map]
    constructor
    · intro ⟨hperm,hadj⟩
      let bs := w.map (unSymbol q)
      have hh := hperm.trans ht
      have hbs : List.Perm bs (template a) := by
        have hv := hh.map (unSymbol q)
        have hfun : unSymbol q ∘ symbol p q = (id : Bool → Bool) :=
          funext (unSymbol_symbol hpq)
        simpa [List.map_map,hfun,bs] using hv
      have hback : bs.map (symbol p q) = w := by
        rw [List.map_map]
        have hh' : w.map (symbol p q ∘ unSymbol q) = w.map id := by
          apply List.map_congr_left
          intro x hx
          have hx' := hh.mem_iff.mp hx
          obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx'
          simp [Function.comp_apply,unSymbol_symbol hpq]
        simpa using hh'
      obtain ⟨hl,hc⟩ := (template_perm a bs).mp hbs
      have hah := adj_map hpq bs
      rw [hback,hadj] at hah
      exact ⟨bs,(rowWords_mem a k bs).mpr ⟨hl,hc,hah.symm⟩,hback⟩
    · rintro ⟨bs,hb,rfl⟩
      obtain ⟨hl,hc,ha⟩ := (rowWords_mem a k bs).mp hb
      have hbp := (template_perm a bs).mpr ⟨hl,hc⟩
      exact ⟨(hbp.map (symbol p q)).trans ht.symm,(adj_map hpq bs).trans ha⟩
  unfold primeRow row
  simpa using he.length_eq

theorem actual_prime_factor_family {p q : Nat} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (a : Nat) (ha : 10 ≤ a) :
    ¬ Unimodal (primeRow (p^a*q^3)) := by
  have he : primeRow (p^a*q^3) = row a := funext (primeRow_match hp hq hpq a)
  rw [he]
  exact infinite_family_not_unimodal a ha

theorem actual_row_27648 :
    primeRow 27648 6 = 84 ∧ primeRow 27648 7 = 72 ∧ primeRow 27648 8 = 81 := by
  have hp : Nat.Prime 2 := by decide
  have hq : Nat.Prime 3 := by decide
  have hne : (2 : Nat) ≠ 3 := by decide
  obtain ⟨h6,h7,h8⟩ := exact_paper_entries 10 (by decide)
  have r6 := primeRow_match hp hq hne 10 6
  have r7 := primeRow_match hp hq hne 10 7
  have r8 := primeRow_match hp hq hne 10 8
  exact ⟨r6.trans (h6.trans (by decide)), r7.trans (h7.trans (by decide)),
    r8.trans (h8.trans (by decide))⟩

#print axioms A386577Family.actual_row_27648
#print axioms A386577Family.exact_paper_entries
#print axioms A386577Family.actual_prime_factor_family

end A386577Family
