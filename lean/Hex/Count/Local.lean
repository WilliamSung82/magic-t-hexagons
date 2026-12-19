import Hex.Count.Base

namespace Hex.Count
open scoped Classical
noncomputable section

/-- Advancing a cut by one adds precisely the strip at the old cut. -/
private theorem preSum_succ {n : ℕ} (f : Pos n → Label n) (a : Axis) (i : Fin (2*n)) :
    preSum f (a, i.succ) = preSum f (a, i.castSucc) +
      ∑ x : Pos n, if coord (loc x) a = i.val then (f x).val + 1 else 0 := by
  unfold preSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro x _
  simp only [Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> omega

private theorem balanced_iff_prefix {n M : ℕ} (f : Pos n → Label n) :
    BalancedPos M f ↔ ∀ c : Cut n, preSum f c = c.2.val * M := by
  constructor
  · rintro h ⟨a, i⟩
    induction i using Fin.induction with
    | zero => simp [preSum]
    | succ i ih =>
      simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
      rw [preSum_succ, ih, h a i]
      exact (Nat.succ_mul i.val M).symm
  · intro h a i
    have step := preSum_succ f a i
    rw [h, h] at step
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.succ_mul] at step
    exact Nat.add_left_cancel step.symm

private theorem axis_cases : ∀ a : Axis, a = 0 ∨ a = 1 ∨ a = 2 := by decide

/-- Only the cut indexed by an edge's key separates its two positions. -/
private theorem same_side {n : ℕ} (e : Edge n) (c : Cut n) (h : key e ≠ c) :
    coord (loc (e, true)) c.1 < c.2.val ↔ coord (loc (e, false)) c.1 < c.2.val := by
  rcases e with ⟨a, p, q⟩
  rcases c with ⟨b, i⟩
  have hk : a = b → n + p.val - q.val ≠ i.val := by
    intro hab hi
    exact h (Prod.ext hab (Fin.ext hi))
  rcases axis_cases a with rfl | rfl | rfl <;>
    rcases axis_cases b with rfl | rfl | rfl <;>
    simp [loc, coord, X, Y, Z] at hk ⊢ <;> omega

/-- Outside the fiber, flipping an edge preserves its total prefix contribution. -/
private theorem preSum_restrict {n : ℕ} (u : Pos n → Label n) (s : Edge n → Bool)
    (c : Cut n) :
    preSum (orient u s) c =
      preSum (orient u (extendBits c (fun e => s e.val))) c := by
  unfold preSum
  simp only [Fintype.sum_prod_type (α₁ := Edge n) (α₂ := Bool), Fintype.sum_bool]
  refine Finset.sum_congr rfl ?_
  intro e _
  by_cases h : key e = c
  · simp [orient, extendBits, h]
  · simp only [same_side e c h]
    cases hs : s e <;> simp [orient, extendBits, h, hs, Nat.add_comm]

theorem balanced_iff_local {n M : ℕ} (u : Pos n → Label n) (s : Edge n → Bool) :
    BalancedPos M (orient u s) ↔ ∀ c : Cut n, LocalOK M u c (fun e => s e.val) := by
  rw [balanced_iff_prefix]
  refine forall_congr' fun c => ?_
  unfold LocalOK
  rw [preSum_restrict u s c]

end
end Hex.Count
