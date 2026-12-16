import Hex.Frames

namespace Hex.Rh
open Finset

/-- Retain the frame and its local index until we have used uniqueness of positions. -/
private def slots (fs : Family) (k : ℕ) : List (Frame × ℕ) :=
  fs.flatMap fun f => (List.range (f.pos.len k)).map fun r => (f, r)

private def position (k : ℕ) (s : Frame × ℕ) : ℕ :=
  s.1.pos.atVal k s.2

private theorem mem_slots {fs : Family} {k : ℕ} {f : Frame} {r : ℕ} :
    (f, r) ∈ slots fs k ↔ f ∈ fs ∧ r < f.pos.len k := by
  simp [slots]

private theorem slot_perm {fs : Family} {k n : ℕ} (loc : Located fs k n) :
    ((slots fs k).map (position k)).Perm (List.range n) := by
  unfold Located at loc
  simpa [slots, position, emit, plain, Ray.values, List.map_flatMap, List.flatMap_map,
    Function.comp_def] using loc.map Prod.snd

private theorem slot_at {fs : Family} {k n h : ℕ} (loc : Located fs k n) (hh : h < n) :
    ∃ s ∈ slots fs k, position k s = h :=
  List.mem_map.mp ((slot_perm loc).mem_iff.mpr (List.mem_range.mpr hh))

theorem find_here {fs : Family} {k n : ℕ} (loc : Located fs k n) (h : ℕ) (hh : h < n) :
    ∃ f ∈ fs, ∃ r < f.pos.len k, f.pos.atVal k r = h := by
  obtain ⟨⟨f, r⟩, hs, he⟩ := slot_at loc hh
  obtain ⟨hf, hr⟩ := mem_slots.mp hs
  exact ⟨f, hf, r, hr, he⟩

theorem frame_lt {fs : Family} {k n : ℕ} (loc : Located fs k n) {f : Frame} (hf : f ∈ fs)
    {r : ℕ} (hr : r < f.pos.len k) : f.pos.atVal k r < n := by
  apply List.mem_range.mp
  exact (slot_perm loc).mem_iff.mp (List.mem_map.mpr ⟨(f, r), mem_slots.mpr ⟨hf, hr⟩, rfl⟩)

private theorem exists_runs {fs : Family} {k n : ℕ} (loc : Located fs k n) (sel : Select) :
    ∃ U : Line, Runs fs sel k U := by
  let U : Line := fun b h =>
    if hh : h < n then
      let s := Classical.choose (slot_at loc hh)
      ((sel s.1 b).atVal k s.2 : ℤ)
    else 0
  refine ⟨U, ?_⟩
  intro f hf r hr b _
  have hh := frame_lt loc hf hr
  have hs := Classical.choose_spec (slot_at loc hh)
  have uniq : Classical.choose (slot_at loc hh) = (f, r) :=
    List.inj_on_of_nodup_map ((slot_perm loc).symm.nodup List.nodup_range)
      hs.1 (mem_slots.mpr ⟨hf, hr⟩) hs.2
  simp only [U, dite_eq_left hh, uniq]

/-- Reading a row in order of position only permutes the selected ray values. -/
private theorem row_perm {fs : Family} {k n : ℕ} {sel : Select} {U : Line}
    (loc : Located fs k n) (ok : arityOK fs sel = true) (runs : Runs fs sel k U)
    {b : ℕ} (hb : b < 6) :
    ((List.range n).map (U b)).Perm
      (((rowRays fs sel b).flatMap (fun v => v.values k)).map (fun x : ℕ => (x : ℤ))) := by
  apply ((slot_perm loc).symm.map (U b)).trans
  apply List.Perm.of_eq
  simp only [slots, position, rowRays, Ray.values, List.map_map, List.map_flatMap,
    List.flatMap_map, Function.comp_def]
  apply List.flatMap_congr
  intro f hf
  have hd : (sel f b).d = 0 ↔ f.pos.d = 0 :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok f hf) b (List.mem_range.mpr hb))
  have hlen : (sel f b).len k = f.pos.len k := by simp only [Ray.len, hd]
  rw [hlen]
  exact List.map_congr_left fun r hr => runs f hf r (List.mem_range.mp hr) b hb

theorem line_exists {fs : Family} {k n : ℕ} (loc : Located fs k n) (sel : Select)
    (ok : arityOK fs sel = true)
    (cov : (emit (plain (allRays fs sel)) k).Perm ((List.range (6*n)).map (fun i => (0,i+1)))) :
    ∃ U : Line, Runs fs sel k U ∧ supplies n U ∧
      ∀ b < 6, (∑ h ∈ range n, U b h) = summed (rowRays fs sel b) k := by
  obtain ⟨U, runs⟩ := exists_runs loc sel
  refine ⟨U, runs, ?_, ?_⟩
  · intro v hv hvn
    have hm : (0, v) ∈ emit (plain (allRays fs sel)) k :=
      cov.mem_iff.mpr (List.mem_map.mpr ⟨v - 1, List.mem_range.mpr (by omega), by simp [hv]⟩)
    have hrow : ∃ b < 6, v ∈ (rowRays fs sel b).flatMap (fun w => w.values k) := by
      simpa [emit, plain, allRays, List.flatMap_map, List.flatMap_assoc] using hm
    obtain ⟨b, hb, hval⟩ := hrow
    obtain ⟨h, hh, he⟩ := List.mem_map.mp
      ((row_perm loc ok runs hb).mem_iff.mpr (List.mem_map_of_mem hval))
    exact ⟨b, h, hb, List.mem_range.mp hh, he⟩
  · intro b hb
    have e : range n = (List.range n).toFinset := by ext; simp
    rw [e, List.sum_toFinset _ List.nodup_range, (row_perm loc ok runs hb).sum_eq]
    simp [summed, List.map_flatMap, ← List.map_eq_flatMap, Function.comp_def]

end Hex.Rh
