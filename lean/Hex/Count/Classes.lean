import Hex.Count.Formula
import Hex.Count.Symmetry
import Hex.Count.Delta

/-! Enumeration of normal T-hexagons up to congruence. -/
namespace Hex.Count
open scoped Classical
noncomputable section

theorem no_odd_classes {n : ℕ} (ho : n % 2 ≠ 0) (M : ℕ) :
    classCount n M = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  exact ⟨fun q => ho (force_target (by omega) q.out).1⟩

/-- The identity holds also at side one, where there are no solutions. -/
theorem twelve_classes {n : ℕ} (hn : 0 < n) (M : ℕ) :
    12 * classCount n M = ∑ u : Allocation n, ∏ c : Cut n, ways M u.val c := by
  rw [← labelled_count]
  by_cases h : 2 ≤ n
  · exact (symmetry_count n M h).symm
  · have ho : n % 2 ≠ 0 := by omega
    rw [zero_if_odd ho, no_odd_classes ho, Nat.mul_zero]

/-- Exact count for every positive side, with zero for odd sides. -/
theorem count_all {n : ℕ} (hn : 0 < n) :
    classCount n (target n) =
      if n % 2 = 0 then
        (∑ u : Allocation n, ∏ c : Cut n, ways (target n) u.val c) / 12
      else 0 := by
  split
  · rw [← twelve_classes hn, Nat.mul_div_cancel_left _ (by decide : 0 < 12)]
  · exact no_odd_classes (by assumption) _

end
end Hex.Count
