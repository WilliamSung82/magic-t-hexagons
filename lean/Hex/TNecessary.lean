import Hex.Tri

namespace Hex

private theorem tX_mem {n : ℕ} {c : Cell} (hc : c ∈ tCells n) : X c ∈ tIndices n := by
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp hc
  obtain ⟨y, _, h⟩ := List.mem_flatMap.mp h
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp h
  exact hx

-- Each triangle contributes its label to exactly one X-line.
private theorem sum_x_lines {n : ℕ} (g : Grid)
    (hx : ∀ e ∈ g, X e.1 ∈ tIndices n) :
    ((tIndices n).map fun i => line g X i).sum = (g.map Prod.snd).sum := by
  induction g with
  | nil => simp [line]
  | cons e g ih =>
    have he := List.mem_range.mp (hx e (by simp))
    have ht := ih (fun x h => hx x (List.mem_cons_of_mem _ h))
    simp only [line, List.map_cons, List.sum_cons, List.sum_map_add] at ht ⊢
    rw [ht, List.sum_map_eq_nsmul_single (X e.1)]
    · simp [tIndices, List.count_range, he]
    · intro i hi _
      simp [Ne.symm hi]

private theorem twice_label_sum (k : ℕ) :
    2 * ((List.range k).map (· + 1)).sum = k * (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Nat.mul_add, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [Nat.mul_succ k.succ k.succ, Nat.succ_mul k k.succ, Nat.succ_eq_add_one]
    omega

/-- A positive side length must be even, and it determines the common line sum. -/
theorem tNecessary {n M : ℕ} (hn : 0 < n) (h : TPossible n M) :
    n % 2 = 0 ∧ 2 * M = 3 * n * (6 * n ^ 2 + 1) := by
  obtain ⟨g, hc, hl, hm⟩ := h
  have total : 2 * n * M = (tLabels n).sum := by
    rw [← hl.sum_eq, ← sum_x_lines (n := n) g
      (fun _ he => tX_mem (hc.mem_iff.mp (List.mem_map_of_mem he)))]
    rw [List.map_congr_left (g := fun _ => M) (fun i hi => (hm i hi).1)]
    simp [tIndices, List.map_const']
  have factor : 6 * n ^ 2 = 2 * n * (3 * n) := by
    rw [Nat.pow_two, Nat.mul_assoc 2 n, Nat.mul_left_comm n 3, ← Nat.mul_assoc 2 3]
  have eq : 2 * M = 3 * n * (6 * n ^ 2 + 1) := by
    apply Nat.mul_left_cancel (show 0 < 2 * n by omega)
    rw [Nat.mul_left_comm (2 * n) 2, total, tLabels, twice_label_sum,
      ← Nat.mul_assoc (2 * n) (3 * n), ← factor]
  refine ⟨?_, eq⟩
  have even : (3 * n * (6 * n ^ 2 + 1)) % 2 = 0 := by rw [← eq]; omega
  rw [Nat.mul_mod, show (6 * n ^ 2 + 1) % 2 = 1 by omega, Nat.mul_one] at even
  omega

end Hex
