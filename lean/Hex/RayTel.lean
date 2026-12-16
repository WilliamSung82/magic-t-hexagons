import Hex.RaySort

/-! Telescoping with step D and recovery of multiplicities for tagged values. -/

namespace Hex.Rh.RayCheck

abbrev Value := ℕ × ℕ

def total {α : Type} (f : α → ℤ) (xs : List α) : ℤ :=
  (xs.map f).sum

theorem total_append {α : Type} (f : α → ℤ) (xs ys : List α) :
    total f (xs ++ ys) = total f xs + total f ys := by
  simp only [total, List.map_append, List.sum_append]

private theorem total_sub {α : Type} (f g : α → ℤ) (xs : List α) :
    total (fun x => f x - g x) xs = total f xs - total g xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

/-- Split the range of length n + m at n and m, respectively. -/
theorem telescope (g : ℕ → ℤ) (n m : ℕ) :
    total (fun i => g i - g (m + i)) (List.range n) =
      total g (List.range m) - total (fun j => g (n + j)) (List.range m) := by
  have h := congrArg (fun s => total g (List.range s)) (Nat.add_comm n m)
  rw [total_sub]
  simp only [total, List.range_add, List.map_append, List.sum_append, List.map_map,
    Function.comp_def] at *
  omega

def diff (D : ℕ) (f : Value → ℤ) (x : Value) : ℤ :=
  f x - f (x.1, x.2 + D)

private def atom (p x : Value) : ℤ := if x = p then 1 else 0

private theorem total_atom (p : Value) (xs : List Value) :
    total (atom p) xs = (xs.count p : ℤ) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [List.count_cons]
    change atom p x + total (atom p) xs = _
    rw [ih]
    by_cases h : x = p <;> simp [atom, h, add_comm]

/-- Testing at (t,n) recovers its count minus the count at (t,n-D) when n ≥ D.
Strict positivity makes this a triangular system on the natural numbers. -/
theorem perm_of_diff {D : ℕ} (pos : 0 < D) {xs ys : List Value}
    (h : ∀ f, total (diff D f) xs = total (diff D f) ys) : xs.Perm ys := by
  apply List.perm_iff_count.mpr
  rintro ⟨t,n⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have eq := h (atom (t, n))
    unfold diff at eq
    rw [total_sub, total_sub, total_atom, total_atom] at eq
    have shift : (fun x : Value => atom (t, n) (x.1, x.2 + D)) =
        if D ≤ n then atom (t, n - D) else fun _ => 0 := by
      funext ⟨s, z⟩
      by_cases hn : D ≤ n
      · simp [atom, hn, show z + D = n ↔ z = n - D by omega]
      · simp [atom, hn, show z + D ≠ n by omega]
    rw [shift] at eq
    by_cases hn : D ≤ n
    · rw [ite_eq_left hn, total_atom, total_atom, ih (n - D) (by omega)] at eq
      omega
    · simp [hn, total] at eq
      omega

end Hex.Rh.RayCheck
