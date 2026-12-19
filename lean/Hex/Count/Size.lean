import Hex.Count.Base

namespace Hex.Count
open scoped Classical
noncomputable section

private theorem fiber_coord {n : ℕ} {c : Cut n} (x : Fiber c) :
    n + x.val.2.1.val - x.val.2.2.val = c.2.val :=
  congrArg (fun d : Cut n => d.2.val) x.property

/-- For a cut at or below the midpoint, the first index determines the second. -/
private def lowerEquiv {n : ℕ} (c : Cut n) (h : c.2.val ≤ n) :
    Fiber c ≃ Fin c.2.val where
  toFun x := ⟨x.val.2.1.val, by
    have := fiber_coord x
    omega⟩
  invFun i :=
    ⟨(c.1, ⟨i.val, by omega⟩, ⟨n + i.val - c.2.val, by omega⟩), by
      refine Prod.ext rfl (Fin.ext ?_)
      change n + i.val - (n + i.val - c.2.val) = c.2.val
      omega⟩
  left_inv x := by
    apply Subtype.ext
    refine Prod.ext (congrArg (fun d : Cut n => d.1) x.property.symm) (Prod.ext rfl ?_)
    apply Fin.ext
    change n + x.val.2.1.val - c.2.val = x.val.2.2.val
    have := fiber_coord x
    omega
  right_inv _ := rfl

/-- Above the midpoint, use the second index instead. -/
private def upperEquiv {n : ℕ} (c : Cut n) (h : n < c.2.val) :
    Fiber c ≃ Fin (2*n - c.2.val) where
  toFun x := ⟨x.val.2.2.val, by
    have := fiber_coord x
    omega⟩
  invFun i :=
    ⟨(c.1, ⟨c.2.val + i.val - n, by omega⟩, ⟨i.val, by omega⟩), by
      refine Prod.ext rfl (Fin.ext ?_)
      change n + (c.2.val + i.val - n) - i.val = c.2.val
      omega⟩
  left_inv x := by
    apply Subtype.ext
    refine Prod.ext (congrArg (fun d : Cut n => d.1) x.property.symm) (Prod.ext ?_ rfl)
    apply Fin.ext
    change c.2.val + x.val.2.2.val - n = x.val.2.1.val
    have := fiber_coord x
    omega
  right_inv _ := rfl

theorem fiber_size {n : ℕ} (c : Cut n) :
    Fintype.card (Fiber c) = min c.2.val (2*n - c.2.val) := by
  rcases le_or_gt c.2.val n with h | h
  · rw [Fintype.card_congr (lowerEquiv c h), Fintype.card_fin, Nat.min_eq_left (by omega)]
  · rw [Fintype.card_congr (upperEquiv c h), Fintype.card_fin, Nat.min_eq_right (by omega)]

/-- Increasing the side length adds two empty endpoint cuts per axis and
doubles the number of assignments at every interior cut. -/
private theorem axis_sum (n : ℕ) :
    (∑ k ∈ Finset.range (2*n+1), (2 : ℕ) ^ min k (2*n - k)) + 2 = 3 * 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have middle :
        (∑ k ∈ Finset.range (2*n+1), (2 : ℕ) ^ min (k+1) (2*(n+1) - (k+1))) =
          (∑ k ∈ Finset.range (2*n+1), (2 : ℕ) ^ min k (2*n - k)) * 2 := by
      rw [Nat.mul_two, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro k hk
      have := Finset.mem_range.mp hk
      rw [show min (k+1) (2*(n+1) - (k+1)) = min k (2*n - k) + 1 by omega, pow_succ, Nat.mul_two]
    have width : Finset.range (2*(n+1)) = Finset.range (2*n+1+1) :=
      congrArg Finset.range (by omega)
    rw [Finset.sum_range_succ, Nat.sub_self, Nat.min_zero, pow_zero, width,
        Finset.sum_range_succ', middle, Nat.zero_min, pow_zero, pow_succ]
    omega

/-- Count all Boolean assignments over all cuts, including empty endpoint cuts. -/
theorem sum_two_pow_fiber_size (n : ℕ) :
    (∑ c : Cut n, (2 : ℕ) ^ Fintype.card (Fiber c)) + 6 = 9 * 2^n := by
  simp_rw [fiber_size]
  rw [Fintype.sum_prod_type]
  have h : (∑ i : Fin (2*n+1), (2 : ℕ) ^ min i.val (2*n - i.val)) + 2 = 3 * 2^n := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (2 : ℕ) ^ min k (2*n - k))]
    exact axis_sum n
  simp only [Finset.sum_const, Finset.card_univ, Axis, Fintype.card_fin, succ_nsmul, zero_nsmul]
  omega

end
end Hex.Count
