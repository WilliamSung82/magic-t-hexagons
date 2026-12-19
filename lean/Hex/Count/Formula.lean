import Hex.Count.Board
import Hex.Count.Local
import Hex.Count.Product
import Hex.Count.Size
import Hex.Count.Sort
import Hex.Count.Target

/-! A finite sum of products for normal triangular hexagons. -/
namespace Hex.Count
open scoped Classical
noncomputable section

/-- For one unordered allocation, all the cut multiplicities are independent. -/
theorem orientations_count {n : ℕ} (M : ℕ) (u : Pos n → Label n) :
    Fintype.card {s : Edge n → Bool // BalancedPos M (orient u s)} =
      ∏ c : Cut n, ways M u c := by
  refine Eq.trans ?_ (fiber_count (M := M) u)
  exact Fintype.card_congr (Equiv.subtypeEquivRight (balanced_iff_local u))

/-- The right-hand side makes no reference to globally balanced solutions. -/
theorem labelled_count (n M : ℕ) :
    Fintype.card (Solutions n M) =
      ∑ u : Allocation n, ∏ c : Cut n, ways M u.val c := by
  rw [board_count, sorted_count]
  exact Finset.sum_congr rfl fun u _ => orientations_count M u.val

theorem local_tests (n : ℕ) :
    (∑ c : Cut n, Fintype.card (Fiber c → Bool)) + 6 = 9 * 2^n := by
  simp only [local_candidates_card]
  exact sum_two_pow_fiber_size n

end
end Hex.Count
