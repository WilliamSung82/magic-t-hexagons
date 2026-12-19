import Hex.Count.Base

/-! The label sum fixes the target even if the count is defined for any proposed sum. -/
namespace Hex.Count
open scoped Classical
noncomputable section

def target (n : ℕ) := 3 * n * (6*n^2+1) / 2

private theorem doubleTotal (N : ℕ) :
    2 * (∑ i : Fin N, (i.val + 1)) = N * (N+1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1)]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

private theorem x_lt {n : ℕ} (x : Point n) : coord x.val 0 < 2*n := by
  rcases x with ⟨x,hx⟩
  have hx := List.mem_toFinset.mp hx
  rw [tCells_eq] at hx
  obtain ⟨i,hi,rest⟩ := List.mem_flatMap.mp hx
  obtain ⟨_,_,rest'⟩ := List.mem_flatMap.mp rest
  obtain ⟨_,_,he⟩ := List.mem_map.mp rest'
  change coord x 0 < 2*n
  rw [← he]
  exact List.mem_range.mp hi

/-- Every normal solution has the indicated common sum, and its side must be even. -/
theorem force_target {n M : ℕ} (hn : 0 < n) (f : Solutions n M) :
    n % 2 = 0 ∧ M = target n := by
  have ht : (2*n)*M = ∑ i : Label n, (i.val+1) := by
    calc
      _ = ∑ _ : Fin (2*n), M := by simp
      _ = ∑ i : Fin (2*n), ∑ x : Point n,
        if coord x.val 0 = i.val then (f.val x).val + 1 else 0 :=
        Finset.sum_congr rfl (fun i _ => (f.property.2 0 i).symm)
      _ = ∑ x : Point n, ((f.val x).val + 1) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_eq_single (⟨coord x.val 0, x_lt x⟩ : Fin (2*n))]
        · simp
        · intro i _ ne
          exact ite_eq_right (fun h => ne (Fin.ext h.symm))
        · simp
      _ = _ := Fintype.sum_bijective f.val f.property.1 _ _ (fun _ => rfl)
  have htotal := doubleTotal (6*n^2)
  have eq : 2 * M = 3 * n * (6*n^2+1) := by
    apply Nat.mul_left_cancel (show 0 < 2*n by omega)
    calc
      _ = 2 * ((2*n)*M) := by ring
      _ = 6*n^2 * (6*n^2+1) := by rw [ht]; exact htotal
      _ = _ := by ring
  constructor
  · have h : 3 * n * (6*n^2+1) % 2 = 0 := by rw [← eq]; omega
    rw [Nat.mul_mod, show (6*n^2+1)%2 = 1 by omega, Nat.mul_one] at h
    omega
  · unfold target
    omega

theorem zero_if_odd {n : ℕ} (ho : n % 2 ≠ 0) (M : ℕ) :
    Fintype.card (Solutions n M) = 0 := by
  exact Fintype.card_eq_zero_iff.mpr ⟨fun f => ho (force_target (by omega) f).1⟩

end
end Hex.Count
