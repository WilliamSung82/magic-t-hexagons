import Hex.Count.Base

namespace Hex.Count
open scoped Classical
noncomputable section

def subsetCount {α : Type} [Fintype α] (w : α → ℕ) (r : ℕ) : ℕ :=
  Fintype.card {s : α → Bool // (∑ e : α, if s e then w e else 0) = r}

/-- Each list entry may be taken once, even when different entries have equal weight. -/
def subsetDP {α : Type} (w : α → ℕ) : List α → ℕ → ℕ
  | [], r => if r = 0 then 1 else 0
  | a :: l, r => subsetDP w l r + if w a ≤ r then subsetDP w l (r - w a) else 0

theorem subsetDP_nil {α : Type} (w : α → ℕ) (r : ℕ) :
    subsetDP w [] r = if r = 0 then 1 else 0 := rfl

theorem subsetDP_cons {α : Type} (w : α → ℕ) (a : α) (l : List α) (r : ℕ) :
    subsetDP w (a :: l) r =
      subsetDP w l r + if w a ≤ r then subsetDP w l (r - w a) else 0 := rfl

theorem subsetDP_cons_of_lt {α : Type} (w : α → ℕ) (a : α) (l : List α) {r : ℕ}
    (h : r < w a) : subsetDP w (a :: l) r = subsetDP w l r := by
  simp [subsetDP_cons, Nat.not_le_of_lt h]

variable {α : Type} [Fintype α]

/-- Use the ambient equality decision on indices when unfolding the Boolean count. -/
theorem subsetCount_eq_card [DecidableEq α] (w : α → ℕ) (r : ℕ) :
    subsetCount w r =
      Fintype.card {s : α → Bool // (∑ e : α, if s e then w e else 0) = r} := by
  unfold subsetCount
  exact congrArg (@Fintype.card _) (Subsingleton.elim _ _)

theorem subsetCount_empty [IsEmpty α] (w : α → ℕ) (r : ℕ) :
    subsetCount w r = if r = 0 then 1 else 0 := by
  simp [subsetCount, Fintype.card_subtype, eq_comm (a := r)]
  split <;> simp

private theorem subsetCount_sum [DecidableEq α] (w : α → ℕ) (r : ℕ) :
    subsetCount w r = ∑ s : α → Bool,
      if (∑ e : α, if s e then w e else 0) = r then 1 else 0 := by
  rw [subsetCount, Fintype.card_subtype, Finset.card_filter]

private theorem subsetCount_equiv {β : Type} [Fintype β] (e : β ≃ α) (w : α → ℕ) (r : ℕ) :
    subsetCount w r = subsetCount (fun b => w (e b)) r := by
  rw [subsetCount_sum, subsetCount_sum]
  apply Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl Bool))
  intro s
  rw [← e.sum_comp (fun a => if s a then w a else 0)]
  rfl

private theorem subsetCount_option (w : Option α → ℕ) (r : ℕ) :
    subsetCount w r = subsetCount (fun x => w (some x)) r +
      if w none ≤ r then subsetCount (fun x => w (some x)) (r - w none) else 0 := by
  let split : (Option α → Bool) ≃ Bool × (α → Bool) :=
    Equiv.piOptionEquivProd (β := fun _ => Bool)
  rw [subsetCount_sum, ← split.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    Nat.add_comm]
  simp only [Fintype.sum_option, split, Equiv.piOptionEquivProd, Equiv.coe_fn_symm_mk,
    ite_true, Bool.false_eq_true, ite_false, zero_add, subsetCount_sum]
  congr 1
  split
  · apply Finset.sum_congr rfl
    intro s _
    congr 1
    exact propext (by omega)
  · apply Finset.sum_eq_zero
    intro s _
    exact ite_eq_right (by omega)

/-- Partition subsets according to whether they contain the chosen element. -/
theorem subsetCount_remove (w : α → ℕ) (a : α) (r : ℕ) :
    subsetCount w r =
      subsetCount (fun b : {x : α // x ≠ a} => w b.val) r +
      if w a ≤ r then subsetCount (fun b : {x : α // x ≠ a} => w b.val) (r - w a)
      else 0 := by
  rw [subsetCount_equiv (Equiv.optionSubtypeNe a), subsetCount_option]
  rfl

omit [Fintype α] in
private theorem subsetDP_enum (w : α → ℕ) (l : List α) (hd : l.Nodup)
    {β : Type} [Fintype β] (f : β → α) (hi : Function.Injective f)
    (he : ∀ a, a ∈ l ↔ ∃ b, f b = a) (r : ℕ) :
    subsetCount (fun b => w (f b)) r = subsetDP w l r := by
  induction l generalizing β r with
  | nil =>
    let : IsEmpty β := ⟨fun b => List.not_mem_nil ((he (f b)).mpr ⟨b, rfl⟩)⟩
    rw [subsetCount_empty, subsetDP]
  | cons a l ih =>
    obtain ⟨ha, hd'⟩ := List.nodup_cons.mp hd
    obtain ⟨b, hb⟩ := (he a).mp List.mem_cons_self
    subst a
    let g : {x : β // x ≠ b} → α := fun x => f x.val
    have hg : ∀ a, a ∈ l ↔ ∃ x, g x = a := by
      intro a
      constructor
      · intro h
        obtain ⟨x, rfl⟩ := (he a).mp (List.mem_cons_of_mem _ h)
        exact ⟨⟨x, fun hx => ha (hx ▸ h)⟩, rfl⟩
      · rintro ⟨x, rfl⟩
        exact (List.mem_cons.mp ((he (g x)).mpr ⟨x.val, rfl⟩)).resolve_left
          (fun h => x.property (hi h))
    have step := ih hd' g (hi.comp Subtype.val_injective) hg
    rw [subsetCount_remove _ b, subsetDP]
    simp only [g] at step
    rw [step, step]

/-- Any duplicate-free enumeration of the ground type gives the same subset count. -/
theorem subsetCount_eq_dp (w : α → ℕ) (l : List α) (hd : l.Nodup)
    (hall : ∀ a : α, a ∈ l) (r : ℕ) :
    subsetCount w r = subsetDP w l r :=
  subsetDP_enum w l hd id Function.injective_id
    (fun a => ⟨fun _ => ⟨a, rfl⟩, fun _ => hall a⟩) r

theorem subsetCount_eq_dp_univ (w : α → ℕ) (r : ℕ) :
    subsetCount w r = subsetDP w (Finset.univ : Finset α).toList r :=
  subsetCount_eq_dp w _ Finset.univ.nodup_toList (by simp) r

end
end Hex.Count
