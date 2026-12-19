import Hex.Count.Base

/-! Reindex the raw triangular board by the two positions of each lozenge. -/
namespace Hex.Count
open scoped Classical
noncomputable section

private theorem mem_board {n x y z : ℕ} :
    (x, y, z) ∈ (tCells n).toFinset ↔
      x < 2*n ∧ y < 2*n ∧ z < 2*n ∧
      (x + y + z = 3*n - 2 ∨ x + y + z = 3*n - 1) := by
  simp [tCells_eq, tIndices]

theorem loc_mem {n : ℕ} (u : Pos n) : loc u ∈ (tCells n).toFinset := by
  rcases u with ⟨⟨a, p, q⟩, b⟩
  simp only [loc]
  split_ifs <;> rw [mem_board] <;> omega

private def cycleCell (a : Axis) (c : Cell) : Cell :=
  if a.val = 0 then c else if a.val = 1 then (Z c, X c, Y c) else (Y c, Z c, X c)

/-- The cyclic transition from a low to a high coordinate fixes the axis. -/
private theorem cycle_unique {n x y z x' y' z' : ℕ} {a a' : Axis}
    (hy : y < n) (hz : n ≤ z) (hy' : y' < n) (hz' : n ≤ z')
    (h : cycleCell a (x, y, z) = cycleCell a' (x', y', z')) :
    a = a' ∧ x = x' ∧ y = y' ∧ z = z' := by
  rw [Fin.ext_iff]
  unfold cycleCell at h
  split_ifs at h <;> simp only [X, Y, Z, Prod.mk.injEq] at h <;> omega

private def unturned {n : ℕ} (p q : Fin n) (b : Bool) : Cell :=
  (n + p.val - q.val - 1 + (if b then 1 else 0), n - 1 - p.val, n + q.val)

theorem loc_injective (n : ℕ) : Function.Injective (@loc n) := by
  rintro ⟨⟨a, p, q⟩, b⟩ ⟨⟨a', p', q'⟩, b'⟩ h
  change cycleCell a (unturned p q b) = cycleCell a' (unturned p' q' b') at h
  unfold unturned at h
  obtain ⟨rfl, hx, hy, hz⟩ := cycle_unique (n := n) (by omega) (by omega)
    (by omega) (by omega) h
  have hp : p = p' := Fin.ext (by omega)
  have hq : q = q' := Fin.ext (by omega)
  subst p' q'
  cases b <;> cases b' <;> simp_all

private theorem cover_cycle {n x y z : ℕ} (a : Axis)
    (hy : y < n) (hz : n ≤ z) (hz' : z < 2*n)
    (hs : x + y + z = 3*n - 2 ∨ x + y + z = 3*n - 1) :
    ∃ u : Pos n, loc u = cycleCell a (x, y, z) := by
  let p : Fin n := ⟨n - 1 - y, by omega⟩
  let q : Fin n := ⟨z - n, by omega⟩
  let b := decide (x + y + z = 3*n - 1)
  refine ⟨((a, p, q), b), ?_⟩
  change cycleCell a (unturned p q b) = _
  apply congrArg (cycleCell a)
  simp only [unturned, p, q, b, decide_eq_true_eq, Prod.mk.injEq]
  split <;> omega

theorem loc_surjective {n : ℕ} (c : Point n) : ∃ u : Pos n, loc u = c.val := by
  rcases c with ⟨⟨x, y, z⟩, hc⟩
  obtain ⟨hx, hy, hz, hs⟩ := mem_board.mp hc
  have tr : (y < n ∧ n ≤ z) ∨ (z < n ∧ n ≤ x) ∨ (x < n ∧ n ≤ y) := by omega
  rcases tr with h | h | h
  · exact cover_cycle 0 h.1 h.2 hz hs
  · exact cover_cycle (x := y) 1 h.1 h.2 hx (by omega)
  · exact cover_cycle (x := z) 2 h.1 h.2 hy (by omega)

/-- The slot coordinates enumerate the raw board exactly once. -/
def locEquiv (n : ℕ) : Pos n ≃ Point n :=
  Equiv.ofBijective (fun u => ⟨loc u, loc_mem u⟩) (by
    constructor
    · exact fun _ _ h => loc_injective n (congrArg Subtype.val h)
    · intro c
      obtain ⟨u, hu⟩ := loc_surjective c
      exact ⟨u, Subtype.ext hu⟩)

@[simp] theorem locEquiv_val {n : ℕ} (u : Pos n) : (locEquiv n u).val = loc u := rfl

theorem board_count (n M : ℕ) :
    Fintype.card (Solutions n M) = Fintype.card (SlotSolutions n M) := by
  apply Fintype.card_congr
  refine Equiv.subtypeEquiv ((locEquiv n).symm.arrowCongr (Equiv.refl (Label n))) ?_
  intro f
  change (Function.Bijective f ∧ Balanced M f) ↔
    (Function.Bijective (f ∘ locEquiv n) ∧ BalancedPos M (f ∘ locEquiv n))
  rw [(locEquiv n).bijective_comp]
  apply and_congr_right
  intro _
  unfold Balanced BalancedPos
  refine forall_congr' fun a => forall_congr' fun i => ?_
  exact iff_of_eq (congrArg (· = M) (Fintype.sum_equiv (locEquiv n) _ _ (fun _ => rfl)).symm)

end
end Hex.Count
