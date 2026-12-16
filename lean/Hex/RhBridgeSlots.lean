import Hex.RhDef

/-! A board has exactly as many slots as required labels. Thus covering the
labels already gives a permutation, even before casting the entries to ℕ. -/
namespace Hex.Rh.Bridge
open Finset

abbrev Slot := ℕ × ℕ × ℕ

def slots (n : ℕ) : Finset Slot := range 6 ×ˢ (range n ×ˢ range n)

theorem mem_slots {n b t s : ℕ} :
    (b, t, s) ∈ slots n ↔ b < 6 ∧ t < n ∧ s < n := by
  simp [slots]

def entry (F : Board) (q : Slot) : ℤ := F q.1 q.2.1 q.2.2

variable {n : ℕ} {F : Board}

theorem entries_perm (hc : Covers n F) :
    ((slots n).toList.map (entry F)).Perm ((tLabels n).map (fun v : ℕ => (v : ℤ))) := by
  have nd : ((tLabels n).map (fun v : ℕ => (v : ℤ))).Nodup := by
    apply List.Nodup.map (fun _ _ h => Int.ofNat_inj.mp h)
    exact List.nodup_range.map (f := fun j : ℕ => j + 1) (fun _ _ h => Nat.add_right_cancel h)
  symm
  apply List.Subperm.perm_of_length_le
  · apply nd.subperm
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    have hj' := List.mem_range.mp hj
    have hcast : ((6 * n ^ 2 : ℕ) : ℤ) = 6 * (n : ℤ) ^ 2 := by
      simp only [Int.natCast_mul, Int.natCast_pow, Nat.cast_ofNat]
    obtain ⟨b, t, s, hb, ht, hs, hv⟩ :=
      hc (↑(j + 1)) (by omega) (by omega)
    exact List.mem_map.mpr ⟨(b, t, s), mem_toList.mpr (mem_slots.mpr ⟨hb, ht, hs⟩), hv⟩
  · simp [slots, tLabels, pow_two]

theorem entry_pos (hc : Covers n F) {q : Slot} (hq : q ∈ slots n) : 1 ≤ entry F q := by
  have hv := (entries_perm hc).mem_iff.mp (List.mem_map.mpr ⟨q, mem_toList.mpr hq, rfl⟩)
  obtain ⟨a, ha, e⟩ := List.mem_map.mp hv
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
  omega

theorem labels_perm (hc : Covers n F) :
    ((slots n).toList.map (fun q => (entry F q).toNat)).Perm (tLabels n) := by
  simpa [Function.comp_def] using (entries_perm hc).map Int.toNat

end Hex.Rh.Bridge
