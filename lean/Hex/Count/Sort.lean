import Hex.Count.Base

namespace Hex.Count
open scoped Classical
noncomputable section

variable {n : ℕ}

private def flipPos (s : Edge n → Bool) (x : Pos n) : Pos n :=
  (x.1, if s x.1 then !x.2 else x.2)

private theorem flipPos_involutive (s : Edge n → Bool) :
    Function.Involutive (flipPos s) := by
  rintro ⟨e, b⟩
  cases h : s e <;> simp [flipPos, h]

private theorem orient_bijective {f : Pos n → Label n} (hf : Function.Bijective f)
    (s : Edge n → Bool) : Function.Bijective (orient f s) :=
  hf.comp (flipPos_involutive s).bijective

private theorem orient_twice (f : Pos n → Label n) (s : Edge n → Bool) :
    orient (orient f s) s = f :=
  funext fun x => congrArg f (flipPos_involutive s x)

-- A descending pair records exactly the bit needed to restore increasing order.
private def flipBits (f : Pos n → Label n) (e : Edge n) : Bool :=
  decide (f (e, true) < f (e, false))

private theorem orient_sorted {f : Pos n → Label n} (hf : Function.Injective f)
    (e : Edge n) : orient f (flipBits f) (e, false) < orient f (flipBits f) (e, true) := by
  have hne : f (e, false) ≠ f (e, true) := hf.ne (by simp)
  rcases lt_or_gt_of_ne hne with h | h
  · simp [orient, flipBits, not_lt_of_ge h.le, h]
  · simp [orient, flipBits, h]

private theorem flipBits_orient (u : Allocation n) (s : Edge n → Bool) :
    flipBits (orient u.val s) = s := by
  funext e
  have h := u.property.2 e
  cases hs : s e <;> simp [flipBits, orient, hs, h, not_lt_of_ge h.le]

private def sortEquiv (n M : ℕ) :
    SlotSolutions n M ≃ Σ u : Allocation n, {s : Edge n → Bool // BalancedPos M (orient u.val s)} where
  toFun f :=
    ⟨⟨orient f.val (flipBits f.val), orient_bijective f.property.1 _, orient_sorted f.property.1.1⟩,
      ⟨flipBits f.val, by
        change BalancedPos M (orient (orient f.val (flipBits f.val)) (flipBits f.val))
        rw [orient_twice]
        exact f.property.2⟩⟩
  invFun p :=
    ⟨orient p.1.val p.2.val, orient_bijective p.1.property.1 _, p.2.property⟩
  left_inv f := Subtype.ext (orient_twice f.val (flipBits f.val))
  right_inv p := by
    have hb := flipBits_orient p.1 p.2.val
    refine Sigma.subtype_ext (Subtype.ext ?_) hb
    change orient (orient p.1.val p.2.val) (flipBits (orient p.1.val p.2.val)) = p.1.val
    rw [hb, orient_twice]

theorem sorted_count (n M : ℕ) :
    Fintype.card (SlotSolutions n M) =
      ∑ u : Allocation n, Fintype.card {s : Edge n → Bool // BalancedPos M (orient u.val s)} := by
  rw [Fintype.card_congr (sortEquiv n M), Fintype.card_sigma]

-- Without a balance constraint every choice of flip bits is allowed.
private def allocationEquiv (n : ℕ) :
    Allocation n × (Edge n → Bool) ≃ (Pos n ≃ Label n) where
  toFun p := Equiv.ofBijective (orient p.1.val p.2) (orient_bijective p.1.property.1 _)
  invFun f :=
    (⟨orient f (flipBits f), orient_bijective f.bijective _, orient_sorted f.injective⟩,
      flipBits f)
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) (flipBits_orient p.1 p.2)
    change orient (orient p.1.val p.2) (flipBits (orient p.1.val p.2)) = p.1.val
    rw [flipBits_orient, orient_twice]
  right_inv f := Equiv.ext fun x => congrFun (orient_twice f (flipBits f)) x

theorem allocation_count (n : ℕ) :
    Fintype.card (Allocation n) * 2^(3*n^2) = Nat.factorial (6*n^2) := by
  have he : Fintype.card (Edge n) = 3 * n ^ 2 := by
    simp [Edge, Axis, pow_two]
  have hp : Fintype.card (Pos n) = 6 * n ^ 2 := by
    unfold Pos
    rw [Fintype.card_prod, he, Fintype.card_bool]
    ring
  let e : Pos n ≃ Label n := Fintype.equivOfCardEq (hp.trans (Fintype.card_fin _).symm)
  have h := Fintype.card_congr (allocationEquiv n)
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, he, Fintype.card_equiv e, hp] at h
  exact h

end
end Hex.Count
