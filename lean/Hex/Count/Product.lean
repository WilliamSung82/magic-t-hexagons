import Hex.Count.Base

namespace Hex.Count
open scoped Classical
noncomputable section

private def joinBits {n : ℕ} (t : (c : Cut n) → Fiber c → Bool) (e : Edge n) : Bool :=
  t (key e) ⟨e, rfl⟩

private theorem restrict_joinBits {n : ℕ} (t : (c : Cut n) → Fiber c → Bool) (c : Cut n) :
    (fun e : Fiber c => joinBits t e.val) = t c := by
  funext ⟨e, h⟩
  subst c
  rfl

/-- Restrict to each cut, recovering the bit of each edge from its unique cut. -/
private def fiberEquiv {n M : ℕ} (u : Pos n → Label n) :
    {s : Edge n → Bool // ∀ c : Cut n, LocalOK M u c (fun e => s e.val)} ≃
      ((c : Cut n) → {t : Fiber c → Bool // LocalOK M u c t}) where
  toFun s c := ⟨fun e => s.val e.val, s.property c⟩
  invFun t := ⟨joinBits (fun c => (t c).val), fun c => by
    rw [restrict_joinBits]
    exact (t c).property⟩
  left_inv _ := rfl
  right_inv t := by
    funext c
    exact Subtype.ext (restrict_joinBits (fun d => (t d).val) c)

theorem fiber_count {n M : ℕ} (u : Pos n → Label n) :
    Fintype.card {s : Edge n → Bool // ∀ c : Cut n, LocalOK M u c (fun e => s e.val)} =
      ∏ c : Cut n, ways M u c := by
  exact (Fintype.card_congr (fiberEquiv (M := M) u)).trans Fintype.card_pi

/-- Number of bit assignments on a cut before imposing the local constraint. -/
theorem local_candidates_card {n : ℕ} (c : Cut n) :
    Fintype.card (Fiber c → Bool) = 2 ^ Fintype.card (Fiber c) := by
  rw [Fintype.card_fun, Fintype.card_bool]

end
end Hex.Count
