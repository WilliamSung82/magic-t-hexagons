import Hex.RhDef
import Hex.RhBridgeCells
import Hex.RhBridgeCuts
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Realize an aligned integer board as a labelled T-hexagon. -/
namespace Hex.Rh
namespace Bridge
open Finset

noncomputable def grid (n : ℕ) (F : Board) : Grid :=
  (slots n).toList.map fun q => (cellAt n q, (entry F q).toNat)

private def part (n : ℕ) (F : Board) (p : Cell → ℕ) (j b : ℕ) : ℤ :=
  cut n F b (fun t s => p (cellAt n (b, t, s))) j

private def rhombus (n : ℕ) (F : Board) (p : Cell → ℕ) (j i : ℕ) : ℤ :=
  part n F p j (Xb i) + part n F p j (Yb i)

private theorem sum_six (f : ℕ → ℤ) :
    ∑ b ∈ range 6, f b = f 0 + f 1 + (f 2 + f 3) + (f 4 + f 5) := by
  simp only [sum_range_succ, sum_range_zero, zero_add, add_assoc]

variable {n M : ℕ} {F : Board}

/-- Cast a line to ℤ and group the six arrays into the three rhombi. -/
private theorem line_parts (hc : Covers n F) (p : Cell → ℕ) (j : ℕ) :
    (line (grid n F) p j : ℤ) =
      rhombus n F p j 0 + rhombus n F p j 1 + rhombus n F p j 2 := by
  change Int.ofNatHom (line (grid n F) p j) = _
  rw [line, map_list_sum, grid, List.map_map, List.map_map,
      ← List.sum_toFinset _ (slots n).nodup_toList, toList_toFinset]
  trans ∑ b ∈ range 6, part n F p j b
  · rw [slots, sum_product]
    apply sum_congr rfl
    intro b hb
    unfold part cut
    apply sum_congr rfl
    rintro ⟨t, s⟩ hts
    have hq : (b, t, s) ∈ slots n := mem_product.mpr ⟨hb, hts⟩
    change ((if p (cellAt n (b, t, s)) = j then (entry F (b, t, s)).toNat else 0 : ℕ) : ℤ) =
      if p (cellAt n (b, t, s)) = j then entry F (b, t, s) else 0
    split_ifs
    · exact Int.toNat_of_nonneg (le_trans (by decide : (0 : ℤ) ≤ 1) (entry_pos hc hq))
    · rfl
  · exact sum_six (part n F p j)

/-- Start the cyclic sum with the rhombus whose first axis is p. -/
theorem grid_lines (hc : Covers n F) (j : ℕ) :
    (line (grid n F) X j : ℤ) = around n F 0 j ∧
    (line (grid n F) Y j : ℤ) = around n F 1 j ∧
    (line (grid n F) Z j : ℤ) = around n F 2 j := by
  have hx := line_parts hc X j
  have hy := line_parts hc Y j
  have hz := line_parts hc Z j
  rw [add_assoc, add_comm (rhombus n F Y j 0)] at hy
  rw [add_comm _ (rhombus n F Z j 2), ← add_assoc] at hz
  simp only [hx, hy, hz]
  simp [rhombus, part, cellAt, turn, localCell, X, Y, Z, Xb, Yb,
    around, firstCut, secondCut, thirdCut]

theorem around_eq (hn : 0 < n) (ha : Aligned n M F) {i j : ℕ} (hi : i < 3) (hj : j < 2 * n) :
    around n F i j = (M : ℤ) := by
  by_cases h : j < n
  · have hh : n - 1 - j < n :=
      lt_of_le_of_lt (Nat.sub_le _ j) (Nat.sub_lt hn Nat.zero_lt_one)
    calc
      around n F i j = around n F i (n - 1 - (n - 1 - j)) :=
        congrArg (around n F i) (Nat.sub_sub_self (by omega : j ≤ n - 1)).symm
      _ = low n F i (n - 1 - j) := around_low F i hh
      _ = (M : ℤ) := (ha i _ hi hh).1
  · have hh : j - n < n := by omega
    calc
      around n F i j = around n F i (n + (j - n)) :=
        congrArg (around n F i) (Nat.add_sub_of_le (by omega : n ≤ j)).symm
      _ = high n F (i + 1) (j - n) := around_high F i hh
      _ = (M : ℤ) := by
        simpa only [high, Xb, Yb, Nat.mod_mod, Nat.mod_add_mod] using
          (ha ((i + 1) % 3) _ (Nat.mod_lt _ (by decide)) hh).2

end Bridge
open Bridge

/-- The covering and line identities on the six squares suffice for a T-hexagon. -/
theorem realize {n M : ℕ} (hn : 0 < n) (F : Board) (hc : Covers n F) (ha : Aligned n M F) :
    Hex.TPossible n M := by
  refine ⟨grid n F, ?_, ?_, ?_⟩
  · simpa only [grid, List.map_map, Function.comp_def] using cells_perm n
  · simpa only [grid, List.map_map, Function.comp_def] using labels_perm hc
  · intro j hj
    have hj' := List.mem_range.mp hj
    obtain ⟨hx, hy, hz⟩ := grid_lines hc j
    exact ⟨Int.ofNat_inj.mp (hx.trans (around_eq hn ha (by decide) hj')),
           Int.ofNat_inj.mp (hy.trans (around_eq hn ha (by decide) hj')),
           Int.ofNat_inj.mp (hz.trans (around_eq hn ha (by decide) hj'))⟩

end Hex.Rh
