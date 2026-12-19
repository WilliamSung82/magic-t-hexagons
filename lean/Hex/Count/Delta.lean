import Hex.Count.Base

/-! Orienting a sorted pair adds a positive difference at precisely one cut. -/
namespace Hex.Count
open scoped Classical
noncomputable section

variable {n : ℕ}

def gain (u : Allocation n) (e : Edge n) : ℕ :=
  (u.val (e,true)).val - (u.val (e,false)).val

private theorem straddles (e : Edge n) (c : Cut n) (h : key e = c) :
    coord (loc (e,false)) c.1 < c.2.val ∧ ¬ coord (loc (e,true)) c.1 < c.2.val := by
  subst c
  rcases e with ⟨a,p,q⟩
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := (by decide : ∀ i : Axis, i = 0 ∨ i = 1 ∨ i = 2) a
  rcases ha with rfl | rfl | rfl <;> simp [loc, coord, key, X, Y, Z] <;> omega

private theorem extended_sum (u : Allocation n) (c : Cut n) (s : Fiber c → Bool) :
    (∑ e : Fiber c, if s e then gain u e.val else 0) =
      ∑ e : Edge n, if extendBits c s e then gain u e else 0 := by
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro e he
    have h : key e ≠ c := fun h => he ⟨⟨e,h⟩,rfl⟩
    simp [extendBits, h]
  · rintro ⟨e,h⟩
    simp [extendBits, h]

/-- With each pair initially increasing, the remaining deficit is a subset-sum target. -/
theorem local_delta (u : Allocation n) (c : Cut n) (s : Fiber c → Bool) :
    preSum (orient u.val (extendBits c s)) c =
      preSum u.val c + ∑ e : Fiber c, if s e then gain u e.val else 0 := by
  rw [extended_sum]
  unfold preSum
  simp only [Fintype.sum_prod_type (α₁ := Edge n) (α₂ := Bool), Fintype.sum_bool]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro e _
  by_cases h : key e = c
  · obtain ⟨h₁,h₂⟩ := straddles e c h
    have hlt : (u.val (e,false)).val < (u.val (e,true)).val := u.property.2 e
    cases hs : extendBits c s e <;> simp [orient,hs,h₁,h₂,gain]
    omega
  · simp [orient, extendBits, h]

end
end Hex.Count
