import Hex.Count.Factors
import Hex.Count.Extreme

/-! The subset recurrence evaluates each term of the exact counting formula. -/
namespace Hex.Count
open scoped Classical
noncomputable section

def cutRecurrence {n : ℕ} (M : ℕ) (u : Allocation n) (c : Cut n) : ℕ :=
  if preSum u.val c ≤ c.2.val*M then
    subsetDP (fun e : Fiber c => gain u e.val) (Finset.univ : Finset (Fiber c)).toList
      (c.2.val*M - preSum u.val c)
  else 0

theorem factor_eq_recurrence {n : ℕ} (M : ℕ) (u : Allocation n) (c : Cut n) :
    factor M u c = cutRecurrence M u c := by
  unfold factor cutRecurrence
  split
  · exact subsetCount_eq_dp_univ _ _
  · rfl

/-- Exact enumeration by sorted allocations, with an independent recurrence per cut. -/
theorem count_by_recurrence {n : ℕ} (hn : 0 < n) :
    classCount n (target n) =
      if n % 2 = 0 then
        (∑ u : Allocation n, ∏ c : Cut n, cutRecurrence (target n) u c) / 12
      else 0 := by
  rw [count_by_subsets hn]
  simp only [factor_eq_recurrence]

end
end Hex.Count
