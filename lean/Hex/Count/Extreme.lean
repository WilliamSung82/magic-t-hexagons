import Hex.Count.Base

namespace Hex.Count
open scoped Classical
noncomputable section

/-- The six consecutive labels in row r, starting at 6r + 1. -/
def sixBlock (r : ℕ) : Finset ℕ :=
  (Finset.range 6).map ⟨fun k => 6 * r + 1 + k, fun _ _ h => Nat.add_left_cancel h⟩

theorem mem_sixBlock {r x : ℕ} :
    x ∈ sixBlock r ↔ 6 * r + 1 ≤ x ∧ x ≤ 6 * r + 6 := by
  simp only [sixBlock, Finset.mem_map, Finset.mem_range]
  change (∃ k < 6, 6 * r + 1 + k = x) ↔ _
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · intro h
    exact ⟨x - (6 * r + 1), by omega, by omega⟩

theorem card_sixBlock (r : ℕ) : (sixBlock r).card = 6 := by
  simp [sixBlock]

theorem sum_sixBlock (r : ℕ) : ∑ x ∈ sixBlock r, x = 36 * r + 21 := by
  unfold sixBlock
  rw [Finset.sum_map]
  change (∑ k ∈ Finset.range 6, (6 * r + 1 + k)) = _
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

private theorem sum_mono_nat (A : Finset ℕ) (f g : ℕ → ℕ)
    (h : ∀ x ∈ A, f x ≤ g x) : ∑ x ∈ A, f x ≤ ∑ x ∈ A, g x := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact Nat.add_le_add (h x (Finset.mem_insert_self _ _))
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

/-- A set of six labels attaining the largest possible sum must use all six
largest labels. Compare the two differences after removing the common labels. -/
theorem six_largest (s : ℕ) (A : Finset ℕ) (hc : A.card = 6)
    (hb : ∀ x ∈ A, 1 ≤ x ∧ x ≤ 6 * s + 6)
    (hs : ∑ x ∈ A, x = 36 * s + 21) : A = sixBlock s := by
  let B := sixBlock s
  have hcard : A.card = B.card := hc.trans (card_sixBlock s).symm
  apply Finset.eq_of_subset_of_card_le _ hcard.ge
  by_contra h
  have hpos := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr h)
  have hlo := sum_mono_nat (A \ B) (fun x => x) (fun _ => 6 * s) (by
    intro x hx
    obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp hx
    have hbound := hb x ha
    have hexcl : ¬ (6 * s + 1 ≤ x ∧ x ≤ 6 * s + 6) := mt mem_sixBlock.mpr hn
    omega)
  have hhi := sum_mono_nat (B \ A) (fun _ => 6 * s + 1) (fun x => x)
    (fun _ hx => (mem_sixBlock.mp (Finset.mem_sdiff.mp hx).1).1)
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at hlo hhi
  rw [← Finset.card_sdiff_comm hcard] at hhi
  have hlt := lt_of_le_of_lt hlo
    (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hpos) hhi)
  have ha := Finset.sum_sdiff (f := fun x : ℕ => x) (Finset.inter_subset_left : A ∩ B ⊆ A)
  have hb' := Finset.sum_sdiff (f := fun x : ℕ => x) (Finset.inter_subset_right : A ∩ B ⊆ B)
  rw [Finset.sdiff_inter_self_left, hs] at ha
  rw [Finset.sdiff_inter_self_right, show ∑ x ∈ B, x = 36 * s + 21 from sum_sixBlock s] at hb'
  omega

/-- Peel off the largest remaining block. The sum at index zero is unnecessary:
once all higher blocks have been removed, only labels 1 through 6 remain. -/
theorem ordered_six_blocks (n : ℕ) (A : Fin n → Finset ℕ)
    (hc : ∀ r, (A r).card = 6)
    (hb : ∀ r, ∀ x ∈ A r, 1 ≤ x ∧ x ≤ 6 * n)
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hs : ∀ r : Fin n, 0 < r.val → ∑ x ∈ A r, x = 36 * r.val + 21) :
    ∀ r : Fin n, A r = sixBlock r.val := by
  induction n with
  | zero => exact fun r => Fin.elim0 r
  | succ n ih =>
    have top : A (Fin.last n) = sixBlock n := by
      by_cases hn : 0 < n
      · apply six_largest n _ (hc _) _ (hs (Fin.last n) hn)
        intro x hx
        have := hb _ x hx
        omega
      · apply Finset.eq_of_subset_of_card_le _ (by rw [card_sixBlock, hc])
        intro x hx
        have := hb _ x hx
        rw [mem_sixBlock]
        omega
    have lower : ∀ i : Fin n, ∀ x ∈ A i.castSucc, 1 ≤ x ∧ x ≤ 6 * n := by
      intro i x hx
      have hbound := hb _ x hx
      have hdis := hd i.castSucc (Fin.last n) (Fin.castSucc_ne_last i)
      have hout := Finset.disjoint_left.mp hdis hx
      rw [top, mem_sixBlock] at hout
      omega
    intro r
    refine Fin.lastCases top ?_ r
    exact ih (fun i => A i.castSucc) (fun i => hc _) lower
      (fun i j hij => hd _ _ ((Fin.castSucc_injective n).ne hij))
      (fun i hi => hs i.castSucc hi)

/-- For the free positions indexed by (axis, row, side), injectivity and
the three pair sums in each positive row suffice to recover every block. -/
theorem paired_six_blocks (n : ℕ) (f : Axis × Fin n × Bool → ℕ)
    (hf : Function.Injective f) (hb : ∀ p, 1 ≤ f p ∧ f p ≤ 6 * n)
    (hp : ∀ (i : Axis) (r : Fin n), 0 < r.val →
      f (i, r, false) + f (i, r, true) = 12 * r.val + 7) :
    ∀ r : Fin n, Finset.univ.image (fun p : Axis × Bool => f (p.1, r, p.2)) =
      sixBlock r.val := by
  let row (r : Fin n) (p : Axis × Bool) := f (p.1, r, p.2)
  have hinj (r : Fin n) : Function.Injective (row r) := by
    intro p q h
    have he := hf h
    exact congrArg (fun z : Axis × Fin n × Bool => (z.1, z.2.2)) he
  apply ordered_six_blocks n (fun r => Finset.univ.image (row r))
  · intro r
    rw [Finset.card_image_of_injective _ (hinj r)]
    simp [Axis, Fintype.card_prod]
  · intro r x hx
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    exact hb (p.1, r, p.2)
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, _, he⟩ := Finset.mem_image.mp hy
    exact hij (congrArg (fun z : Axis × Fin n × Bool => z.2.1) (hf he.symm))
  · intro r hr
    rw [Finset.sum_image (hinj r).injOn, Fintype.sum_prod_type]
    have hsum (i : Axis) : ∑ b : Bool, row r (i, b) = 12 * r.val + 7 := by
      rw [Fintype.sum_bool, Nat.add_comm]
      exact hp i r hr
    simp only [hsum, Finset.sum_const, Finset.card_univ, Axis, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_id]
    ring

end
end Hex.Count
