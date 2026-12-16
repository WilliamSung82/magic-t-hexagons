import Hex.OddCore
import Hex.RhBridge

/-! The common signed rounding pattern, expressed in the original strip coordinates. -/
namespace Hex

/-- Doubled deviation from the ideal sum. The sign flips convention
after the central pair, so that every even-length prefix is exact. -/
def tSign (n j : ℕ) : ℤ :=
  if j ≤ n then (if j % 2 = 0 then 1 else -1)
  else (if (j-n) % 2 = 0 then 1 else -1)

def TRounded (n : ℕ) (g : Grid) : Prop :=
  (g.map Prod.fst).Perm (tCells n) ∧
  (g.map Prod.snd).Perm (tLabels n) ∧
  ∀ j ∈ tIndices n,
    2 * (line g X j : ℤ) = Rh.OddT.goal n + tSign n j ∧
    2 * (line g Y j : ℤ) = Rh.OddT.goal n + tSign n j ∧
    2 * (line g Z j : ℤ) = Rh.OddT.goal n + tSign n j

def TRoundPossible (n : ℕ) : Prop := ∃ g : Grid, TRounded n g

namespace Rh.OddT
open Bridge

private theorem around_round {n : ℕ} {F : Board} (hn : n%2 = 1)
    (ha : Aligned n F) {i j : ℕ} (hi : i < 3) (hj : j < 2*n) :
    2 * around n F i j = goal n + tSign n j := by
  by_cases h : j < n
  · have hh : n - 1 - j < n := by omega
    have eq : etaL (n-1-j) = tSign n j := by
      unfold etaL tSign
      split_ifs <;> omega
    calc
      _ = 2 * around n F i (n - 1 - (n - 1 - j)) := by rw [Nat.sub_sub_self (by omega : j ≤ n-1)]
      _ = 2 * low n F i (n-1-j) := by rw [around_low F i hh]
      _ = _ := by rw [(ha i _ hi hh).1,eq]
  · have hh : j - n < n := by omega
    have eq : etaH (j-n) = tSign n j := by
      unfold etaH etaL tSign
      split_ifs <;> omega
    calc
      _ = 2 * around n F i (n + (j - n)) := by rw [Nat.add_sub_of_le (by omega : n ≤ j)]
      _ = 2 * high n F (i+1) (j-n) := by rw [around_high F i hh]
      _ = _ := by
        rw [← eq]
        simpa only [high, Xb, Yb, Nat.mod_mod, Nat.mod_add_mod] using
          (ha ((i + 1) % 3) _ (Nat.mod_lt _ (by decide)) hh).2

theorem realize {n : ℕ} (hn : n%2=1) (F : Board) (hc : Covers n F) (ha : Aligned n F) :
    TRoundPossible n := by
  refine ⟨grid n F, ?_, ?_, ?_⟩
  · simpa only [grid, List.map_map, Function.comp_def] using cells_perm n
  · simpa only [grid, List.map_map, Function.comp_def] using labels_perm hc
  · intro j hj
    have hj' := List.mem_range.mp hj
    obtain ⟨hx,hy,hz⟩ := grid_lines hc j
    rw [hx,hy,hz]
    exact ⟨around_round hn ha (by decide) hj', around_round hn ha (by decide) hj',
      around_round hn ha (by decide) hj'⟩

end Rh.OddT
end Hex
