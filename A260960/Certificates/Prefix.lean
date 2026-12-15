import Certificates.Witness

namespace Sun
private structure Row where
  p : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  qs : List ℕ

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def rows : List Row := [
⟨11,3,4,5,[2, 5]⟩,
⟨13,3,4,5,[2, 2, 3]⟩,
⟨17,3,4,5,[2, 2, 2, 2]⟩,
⟨19,8,15,17,[2, 3, 3]⟩,
⟨23,5,12,13,[2, 11]⟩,
⟨29,8,15,17,[2, 2, 7]⟩,
⟨31,6,8,10,[2, 3, 5]⟩,
⟨37,6,8,10,[2, 2, 3, 3]⟩,
⟨41,3,4,5,[2, 2, 2, 5]⟩,
⟨43,5,12,13,[2, 3, 7]⟩,
⟨47,5,12,13,[2, 23]⟩,
⟨53,7,24,25,[2, 2, 13]⟩,
⟨59,3,4,5,[2, 29]⟩,
⟨61,3,4,5,[2, 2, 3, 5]⟩,
⟨67,15,36,39,[2, 3, 11]⟩,
⟨71,7,24,25,[2, 5, 7]⟩,
⟨73,8,15,17,[2, 2, 2, 3, 3]⟩,
⟨79,3,4,5,[2, 3, 13]⟩,
⟨83,3,4,5,[2, 41]⟩,
⟨89,3,4,5,[2, 2, 2, 11]⟩,
⟨97,8,15,17,[2, 2, 2, 2, 2, 3]⟩]

private theorem exhaustive :
    (List.range 100).filter (fun p => decide (7 < p ∧ p.Prime)) = rows.map Row.p := by
  decide +kernel

private theorem checked :
    rows.all (fun r => checkWitness r.p r.a r.b r.c r.qs) = true := by decide +kernel

theorem small_primes {p : ℕ} (hp : p.Prime) (h : 7 < p) (u : p < 100) : Target p := by
  have mem : p ∈ rows.map Row.p := by
    rw [← exhaustive]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr u,decide_eq_true ⟨h,hp⟩⟩
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
  letI : Fact r.p.Prime := ⟨hp⟩
  exact check_sound h (List.all_eq_true.mp checked r hr)
end Sun
