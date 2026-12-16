import Hex.Frames

namespace Hex.Rh
open Finset

/-- If the coefficients are (q, l, s), the sum is q * k * (k - 1) / 2 + l * k + s.
This basis keeps all three coefficients in ℕ. -/
private def rowCoeffs : List Ray → ℕ × ℕ × ℕ
  | [] => (0, 0, 0)
  | v :: xs =>
    let z := rowCoeffs xs
    if v.d = 0 then (z.1, z.2.1 + v.a, z.2.2 + v.b)
    else (z.1 + (2*v.a + v.d), z.2.1 + (v.a + v.b), z.2.2)

/-- Compare coefficients with those of the target at size 16*k+c.
Here 1536 = 2 * 3 * 16^2 and 776 = 3 * 16^2 + 8. -/
def rowOK (xs : List Ray) (c : ℕ) (A : ℤ) : Bool :=
  let z := rowCoeffs xs
  z.1 == 1536 && z.2.1 == 96*c + 776 &&
    (z.2.2 : ℤ) == rowTarget c + A

private theorem sum_progression (v : Ray) (k n : ℕ) :
    2 * (((List.range n).map (v.atVal k)).map (fun (x : ℕ) => (x : ℤ))).sum =
      2*(n:ℤ)*((v.a:ℤ)*k + v.b) + (v.d:ℤ)*n*((n:ℤ)-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, mul_add, ih]
    simp [Ray.atVal]
    ring

private theorem summed_eq (xs : List Ray) (k : ℕ) :
    2 * summed xs k =
      ((rowCoeffs xs).1:ℤ)*k*((k:ℤ)-1) +
      2 * (((rowCoeffs xs).2.1:ℤ)*k + (rowCoeffs xs).2.2) := by
  induction xs with
  | nil => simp [summed, rowCoeffs]
  | cons v xs ih =>
    unfold summed at *
    rw [List.flatMap_cons, List.map_append, List.sum_append, mul_add, ih, Ray.values]
    -- In summed the implicit list cast elaborates to bind followed by map id.
    rw [List.map_id', bind_pure_comp (fun x : ℕ => (x : ℤ)), List.map_eq_map,
      sum_progression]
    by_cases hd : v.d = 0 <;> simp [Ray.len, rowCoeffs, hd] <;> ring

private theorem rowOK_iff {xs : List Ray} {c : ℕ} {A : ℤ} :
    rowOK xs c A = true ↔ ∀ k, summed xs k = rowTarget (16*k+c) + A := by
  have ht (k : ℕ) : 2 * (rowTarget (16*k+c) + A) =
      1536*(k:ℤ)*((k:ℤ)-1) + 2 * (((96*c+776:ℕ):ℤ)*k + (rowTarget c + A)) := by
    unfold rowTarget
    rw [show (((16*k+c:ℕ):ℤ)/2) = 8*(k:ℤ) + (c:ℤ)/2 by omega]
    push_cast
    ring
  simp only [rowOK, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨hq, hl⟩, hs⟩ k
    have h := summed_eq xs k
    rw [hq, hl, hs, Nat.cast_ofNat, ← ht] at h
    omega
  · intro h
    -- Evaluations at 0, 1 and 2 determine the three coefficients.
    have eqs (k : ℕ) := (summed_eq xs k).symm.trans
      ((congrArg (fun x : ℤ => 2*x) (h k)).trans (ht k))
    have h₀ := eqs 0
    have h₁ := eqs 1
    have h₂ := eqs 2
    simp at h₀ h₁ h₂
    omega

/-- The polynomial identity works for odd and even offsets. -/
theorem rowOK_all {xs : List Ray} {c : ℕ} {A : ℤ}
    (ok : rowOK xs c A = true) (k : ℕ) :
    summed xs k = rowTarget (16*k+c) + A :=
  rowOK_iff.mp ok k

theorem rowOK_sound {xs : List Ray} {c : ℕ} {A : ℤ}
    (_he : c % 2 = 0) (ok : rowOK xs c A = true) (k : ℕ) :
    summed xs k = rowTarget (16*k+c) + A :=
  rowOK_all ok k

private theorem mem_startTags {fs : Family} {k c tag p : ℕ} :
    (tag, p) ∈ emit (startTags fs c) k ↔
    (p = 16*k+c ∧ tag = 0) ∨
    ∃ f ∈ fs, ∃ r < f.pos.len k, f.pos.atVal k r = p ∧ f.here = tag := by
  simp [emit, startTags, List.mem_flatMap, Ray.values, Ray.len, Ray.atVal,
    and_comm, or_comm, eq_comm]

private theorem mem_endTags {fs : Family} {k initID tag p : ℕ} :
    (tag, p) ∈ emit (endTags fs initID) k ↔
    (p = 0 ∧ tag = initID) ∨
    ∃ f ∈ fs, ∃ r < f.pos.len k, f.pos.atVal k r + 1 = p ∧ f.next = tag := by
  simp [emit, endTags, List.mem_flatMap, Ray.values, Ray.len, Ray.atVal,
    and_comm, eq_comm, add_assoc, add_comm, add_left_comm]

theorem follow_zero {fs : Family} {k c initID : ℕ} (hn : 0 < 16*k+c)
    (ok : (emit (startTags fs c) k).Perm (emit (endTags fs initID) k)) :
    ∃ f ∈ fs, ∃ r < f.pos.len k, f.pos.atVal k r = 0 ∧ f.here = initID := by
  have h : (initID, 0) ∈ emit (endTags fs initID) k :=
    mem_endTags.mpr (.inl ⟨rfl, rfl⟩)
  exact (mem_startTags.mp (ok.mem_iff.mpr h)).resolve_left (fun e => hn.ne e.1)

theorem follow_next {fs : Family} {k c initID : ℕ}
    (ok : (emit (startTags fs c) k).Perm (emit (endTags fs initID) k))
    {f : Frame} (hf : f ∈ fs) {r : ℕ} (hr : r < f.pos.len k) :
    (f.pos.atVal k r + 1 = 16*k+c ∧ f.next = 0) ∨
    ∃ f' ∈ fs, ∃ r' < f'.pos.len k, f'.pos.atVal k r' = f.pos.atVal k r + 1 ∧ f'.here = f.next := by
  have h : (f.next, f.pos.atVal k r + 1) ∈ emit (endTags fs initID) k :=
    mem_endTags.mpr (.inr ⟨f, hf, r, hr, rfl, rfl⟩)
  exact mem_startTags.mp (ok.mem_iff.mpr h)

end Hex.Rh
