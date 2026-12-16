import Hex.Short.Core

/-! Row cancellation for the complementary-row construction. -/

namespace Hex.Rh.Short
open Finset

-- Match each right column with the left column of the same radius.
private theorem rowSplit (m : ℕ) (f : ℕ → ℤ) :
    ∑ s ∈ range (2*m), f s = ∑ r ∈ range m, (f (m+r) + f (m-1-r)) := by
  rw [two_mul, sum_range_add, sum_add_distrib, add_comm]
  congr 1
  have hmem (s : ℕ) (hs : s ∈ range m) : m-1-s ∈ range m := by
    simp only [mem_range] at *
    omega
  have hinv (s : ℕ) (hs : s ∈ range m) : m-1-(m-1-s) = s := by
    rw [mem_range] at hs
    omega
  exact sum_bij' (fun s _ => m-1-s) (fun r _ => m-1-r) hmem hmem hinv hinv
    (fun s hs => congrArg f (hinv s hs).symm)

private theorem rowZero (m b : ℕ) : R (2*m) (a m) b 0 = 0 := by
  rw [R, rowSplit]
  apply sum_eq_zero
  intro r hr
  rw [mem_range] at hr
  simp [a, show m-1-r < m by omega, show m-1-(m-1-r) = r by omega]

private theorem rowPos {m b t : ℕ} (ht : 0 < t) :
    R (2*m) (a m) b t =
      ∑ r ∈ range m, (right m b t r - right m (bar b) (2*m-t) r) := by
  rw [R, rowSplit]
  apply sum_congr rfl
  intro r hr
  rw [mem_range] at hr
  simp [a, ht.ne', show m-1-r < m by omega, show m-1-(m-1-r) = r by omega, sub_eq_add_neg]

-- The first and j-th contributions together start the alternating suffix.
-- Between them the partial sum is f 0, then it alternates between e and 0.
private theorem sumAlternating {m j : ℕ} (hj : 0 < j) (hjm : j < m)
    (f : ℕ → ℤ) (e : ℤ)
    (hex : f 0 + f j = if (m-j)%2 = 0 then e else 0)
    (hgap : ∀ r, 0 < r → r < j → f r = 0)
    (htail : ∀ r, j < r → r < m → f r = if (m-r)%2 = 0 then e else -e) :
    ∑ r ∈ range m, f r = 0 := by
  let p (r : ℕ) : ℤ :=
    if r = 0 then 0 else if r ≤ j then f 0 else if (m-r)%2 = 0 then 0 else e
  have step (r : ℕ) (hr : r < m) : p (r+1) = p r + f r := by
    by_cases hz : r = 0
    · subst r
      simp [p, hj.ne']
    rcases lt_trichotomy r j with h | rfl | h
    · rw [hgap r (by omega) h]
      simp [p, hz, h.le, show r+1 ≤ j by omega]
    · simp [p, hz, hex]
      split_ifs <;> omega
    · rw [htail r h hr]
      simp [p, hz, not_le.mpr h, show ¬ r+1 ≤ j by omega]
      split_ifs <;> omega
  rw [sum_range_induction f p (by simp [p]) m step]
  simp [p, show m ≠ 0 by omega, not_le.mpr hjm]

-- The star occurs only at j = 1. For A and B keep j symbolic, so that
-- cancellations of the shifts hold for all exchange radii at once.
private theorem exchange {j k b : ℕ} (hb : b < 6) (hk : k < 3) (hs : k = 2 → j = 1) :
    (shift j (Fv k b) - shift j (Gv k (bar b))) +
      (shift j (Pv k b) - shift j (Qv k (bar b))) =
        if k = 1 then 0 else D b - E (bar b) := by
  rcases show k = 0 ∨ k = 1 ∨ (k = 2 ∧ j = 1) by omega with rfl | rfl | ⟨rfl, rfl⟩ <;>
    rcases show b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 by omega with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Fv, Gv, Pv, Qv, shift, D, E, bar, six] <;> omega

private theorem pairSum {m b j : ℕ} (hb : b < 6) (hj : 0 < j) (hjm : j < m) :
    ∑ r ∈ range m, (U m b j r - V m (bar b) j r) = 0 := by
  apply sumAlternating hj hjm _ (D b - E (bar b))
  · have hk : kind m j < 3 := by unfold kind; split <;> omega
    have hs : kind m j = 2 → j = 1 := by unfold kind; split <;> omega
    simp only [U, V, hj.ne', ↓reduceIte, exchange hb hk hs]
    unfold kind
    split_ifs <;> omega
  · intro r hr hrj
    simp [U, V, hr.ne', hrj.ne, hrj]
  · intro r hr _
    simp only [U, V, show r ≠ 0 by omega, hr.ne', not_lt.mpr hr.le, bar_bar, ↓reduceIte]
    split <;> omega

private theorem midStart {m b : ℕ} (hm : 2 ≤ m) (hb : b < 6) :
    (L m b - L m (bar b)) + (K (kind m 1) b - K (kind m 1) (bar b)) =
      if (m-1)%2 = 0 then K 0 b - K 0 (bar b) else 0 := by
  rcases show (m%2 = 0 ∧ (m-1)%2 = 1) ∨ (m%2 = 1 ∧ (m-1)%2 = 0) by omega with
    ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    rcases show b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 by omega with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [L, K, kind, h, h', bar, six]

private theorem midFlip {b : ℕ} (hb : b < 6) :
    K 1 b - K 1 (bar b) = -(K 0 b - K 0 (bar b)) := by
  rcases show b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 by omega with
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem midSum {m b : ℕ} (hm : 2 ≤ m) (hb : b < 6) :
    ∑ r ∈ range m, (mid m b r - mid m (bar b) r) = 0 := by
  apply sumAlternating (j := 1) (by omega) hm _ (K 0 b - K 0 (bar b))
  · simp only [mid, one_ne_zero, ↓reduceIte, add_sub_add_left_eq_sub]
    exact midStart hm hb
  · intro r hr hr1
    omega
  · intro r hr _
    simp only [mid, show r ≠ 0 by omega, add_sub_add_left_eq_sub, kind, hr.ne',
      false_and, ↓reduceIte]
    rcases show (m-r)%2 = 0 ∨ (m-r)%2 = 1 by omega with h | h
    · simp [h]
    · simp [h, midFlip hb]

theorem rows {m : ℕ} (hm : 2 ≤ m) : RowRule m := by
  intro b t hb ht
  by_cases ht0 : t = 0
  · subst t
    exact rowZero m b
  rw [rowPos (by omega)]
  have href : 2*m-(2*m-t) = t := by omega
  rcases lt_trichotomy t m with h | rfl | h
  · simp only [right, h.ne, h, show 2*m-t ≠ m by omega, show ¬ 2*m-t < m by omega,
      href, ↓reduceIte]
    exact pairSum hb (by omega) h
  · simp only [right, show 2*t-t = t by omega, ↓reduceIte]
    exact midSum hm hb
  · -- The partner is the negative of the paired sum in the barred array.
    rw [← neg_eq_zero, ← sum_neg_distrib]
    simp only [neg_sub, right, h.ne', not_lt.mpr h.le, show 2*m-t ≠ m by omega,
      show 2*m-t < m by omega, ↓reduceIte]
    simpa only [bar_bar] using
      pairSum (m := m) (j := 2*m-t) (bar_lt hb) (by omega) (by omega)

end Hex.Rh.Short
