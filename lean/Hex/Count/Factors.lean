import Hex.Count.Classes
import Hex.Count.Recurrence

/-! Evaluation of each factor by a single one-dimensional subset-sum problem. -/
namespace Hex.Count
open scoped Classical
noncomputable section

/-- The target deficit is taken from the increasing orientation of every pair.
An overfull prefix is rejected before natural-number subtraction. -/
def factor {n : ℕ} (M : ℕ) (u : Allocation n) (c : Cut n) : ℕ :=
  if preSum u.val c ≤ c.2.val*M then
    subsetCount (fun e : Fiber c => gain u e.val) (c.2.val*M - preSum u.val c)
  else 0

private theorem card_iff {α : Type} {p q : α → Prop}
    {ip : Fintype {a // p a}} {iq : Fintype {a // q a}} (h : ∀ a, p a ↔ q a) :
    @Fintype.card _ ip = @Fintype.card _ iq :=
  @Fintype.card_congr _ _ ip iq (Equiv.subtypeEquivRight h)

theorem ways_eq_factor {n : ℕ} (M : ℕ) (u : Allocation n) (c : Cut n) :
    ways M u.val c = factor M u c := by
  unfold factor
  split
  · unfold ways subsetCount
    refine @card_iff (Fiber c → Bool) _ _ _ _ ?_
    intro s
    unfold LocalOK
    rw [local_delta]
    dsimp only
    omega
  · unfold ways
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun s => ?_⟩
    have h := s.property
    unfold LocalOK at h
    rw [local_delta] at h
    omega

/-- The formula counts all normal fillings up to the 12 geometric symmetries. -/
theorem count_by_subsets {n : ℕ} (hn : 0 < n) :
    classCount n (target n) =
      if n % 2 = 0 then
        (∑ u : Allocation n, ∏ c : Cut n, factor (target n) u c) / 12
      else 0 := by
  rw [count_all hn]
  simp only [ways_eq_factor]

end
end Hex.Count
