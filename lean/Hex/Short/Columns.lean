import Hex.Short.Core

/-! Column sums for the construction by complementary rows. -/
namespace Hex.Rh.Short
open Finset

private theorem array_cases {b : ℕ} (hb : b < 6) :
    b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega

private def colPair (m b r j : ℕ) : ℤ := U m b j r + V m b j r

-- The excess of each pair strictly before the exchange. At the star there
-- are no such pairs, so its value there is immaterial.
private def excess (m b r : ℕ) : ℤ :=
  if (m-r)%2 = 0 then D b + E b - 12 else E (bar b) + D (bar b) - 12

private theorem pair_before {m b r j : ℕ} (hr : 0 < r) (hj : j < r) :
    colPair m b r j = 12 * (2*(r:ℤ)+1) + excess m b r := by
  simp only [colPair, U, V, ite_eq_right (ne_of_gt hr), ite_eq_right (ne_of_gt hj),
    ite_eq_right (not_lt_of_ge hj.le), excess]
  split <;> ring

private theorem pair_after {m b r j : ℕ} (hb : b < 6) (hr : 0 < r) (hj : r < j) :
    colPair m b r j = 12 * (2*(r:ℤ)+1) := by
  have hN : N b + N (bar b) = 12 := by
    rcases array_cases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp only [colPair, U, V, ite_eq_right (ne_of_gt hr), ite_eq_right (ne_of_lt hj), ite_eq_left hj]
  omega

-- The exchange and the middle row cancel all r-1 earlier excesses.
private theorem exchange_pos {m b r : ℕ} (hb : b < 6) (hr : 0 < r) :
    mid m b r + colPair m b r r =
      13 * (2*(r:ℤ)+1) - ((r:ℤ)-1) * excess m b r := by
  simp only [mid, colPair, U, V, ite_eq_right (ne_of_gt hr)]
  by_cases hs : r = 1 ∧ m%2 = 1
  · have hk : kind m r = 2 := ite_eq_left hs
    rw [hk, hs.1]
    rcases array_cases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [K, shift, Pv, Qv, six]
  · simp only [kind, ite_eq_right hs, excess]
    rcases Nat.mod_two_eq_zero_or_one (m-r) with hp | hp <;>
      rw [hp] <;>
      rcases array_cases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [K, shift, Pv, Qv, D, E, bar, six] <;> ring

-- Isolate the r-th term of a word indexed by 1,...,n.
private theorem sum_at {r n : ℕ} (hr : 0 < r) (hn : r ≤ n) (f : ℕ → ℤ)
    {x y : ℤ} (before : ∀ j, j < r → f j = x) (after : ∀ j, r < j → f j = y) :
    (∑ i ∈ range n, f (i+1)) =
      ((r:ℤ)-1) * x + f r + ((n:ℤ)-r) * y := by
  have cut := sum_range_add (fun i => f (i+1)) r (n-r)
  rw [Nat.add_sub_of_le hn] at cut
  have first := sum_range_succ (fun i => f (i+1)) (r-1)
  rw [Nat.sub_add_cancel hr] at first
  have pre : (∑ i ∈ range (r-1), f (i+1)) = ∑ _i ∈ range (r-1), x := by
    refine sum_congr rfl fun i hi => before _ ?_
    have := mem_range.mp hi
    omega
  have post : (∑ i ∈ range (n-r), f (r+i+1)) = ∑ _i ∈ range (n-r), y := by
    exact sum_congr rfl fun i _ => after _ (by omega)
  rw [cut, first, pre, post, sum_const, sum_const, card_range, card_range,
    nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hr, Nat.cast_one, Nat.cast_sub hn]

private theorem positive_sum {m b r : ℕ} (hb : b < 6) (hr : 0 < r) (hrm : r < m) :
    mid m b r + (∑ i ∈ range (m-1), colPair m b r (i+1)) =
      (12*(m:ℤ)-11) * (2*(r:ℤ)+1) := by
  rw [sum_at hr (show r ≤ m-1 by omega) (colPair m b r)
    (fun _ hj => pair_before hr hj) (fun _ hj => pair_after hb hr hj),
    Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
  linarith only [exchange_pos (m := m) hb hr]

-- At radius zero each consecutive AB contributes 24 in every component.
private theorem zero_ab {m b j : ℕ} (hb : b < 6) (hj : 2 ≤ j)
    (hp : (m-(j+1))%2 = 1) :
    colPair m b 0 j + colPair m b 0 (j+1) = 24 := by
  have hA : kind m j = 0 := by unfold kind; split <;> omega
  have hB : kind m (j+1) = 1 := by unfold kind; split <;> omega
  rcases array_cases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [colPair, U, V, hA, hB, shift, Fv, Gv, six]
  omega

-- Prefixes ending in B start with B or *B and extend by AB.
private theorem zero_prefix {m b : ℕ} (hb : b < 6) (n : ℕ) (hp : (m-(n+1))%2 = 1) :
    mid m b 0 + (∑ i ∈ range (n+1), colPair m b 0 (i+1)) = 12*(n:ℤ)+13 := by
  induction n using Nat.twoStepInduction with
  | zero =>
    have he : m%2 = 0 := by omega
    have hB : kind m 1 = 1 := by unfold kind; split <;> omega
    rw [sum_range_one]
    rcases array_cases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [mid, L, he, colPair, U, V, hB, shift, Fv, Gv, six]
  | one =>
    have ho : m%2 = 1 := by omega
    have hs : kind m 1 = 2 := by unfold kind; split <;> omega
    have hB : kind m 2 = 1 := by unfold kind; split <;> omega
    rw [sum_range_succ, sum_range_one]
    rcases array_cases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [mid, L, ho, colPair, U, V, hs, hB, shift, Fv, Gv, six]
  | more n ih _ =>
    have prev := ih (by omega)
    have ab := zero_ab (j := n+2) hb (by omega) hp
    rw [sum_range_succ, sum_range_succ, ← add_assoc, ← add_assoc, prev, add_assoc, ab]
    omega

private theorem paired_sum {m b r : ℕ} (hm : 2 ≤ m) (hb : b < 6) (hr : r < m) :
    mid m b r + (∑ i ∈ range (m-1), colPair m b r (i+1)) =
      (12*(m:ℤ)-11) * (2*(r:ℤ)+1) := by
  by_cases hz : r = 0
  · subst r
    have h := zero_prefix (m := m) hb (m-2) (by omega)
    rw [show m-2+1 = m-1 by omega] at h
    rw [h]
    norm_num
    omega
  · exact positive_sum hb (by omega) hr

-- Reversal of a range, used for the lower half and for column reflection.
private theorem reverse_sum {n : ℕ} {f g : ℕ → ℤ}
    (h : ∀ i < n, f i = g (n-1-i)) :
    (∑ i ∈ range n, f i) = ∑ i ∈ range n, g i := by
  refine sum_nbij' (fun i => n-1-i) (fun i => n-1-i) ?_ ?_ ?_ ?_
    (fun i hi => h i (mem_range.mp hi))
  all_goals simp only [mem_range]; intros; omega

private def tailSum (m b h : ℕ) : ℤ :=
  ∑ i ∈ range (2*m-1), a m b (i+1) h

private theorem right_column {m b h : ℕ} (hm : 2 ≤ m) (hb : b < 6)
    (lo : m ≤ h) (hi : h < 2*m) :
    tailSum m b h = (12*(m:ℤ)-11) * delta m h := by
  let f := fun i => a m b (i+1) h
  have feval (i : ℕ) : f i = right m b (i+1) (h-m) := by
    simp [f, a, not_lt_of_ge lo]
  have cut := sum_range_add f m (m-1)
  rw [show m+(m-1) = 2*m-1 by omega] at cut
  have first := sum_range_succ f (m-1)
  rw [show m-1+1 = m by omega] at first
  have upper : (∑ i ∈ range (m-1), f i) =
      ∑ i ∈ range (m-1), U m b (i+1) (h-m) := by
    refine sum_congr rfl fun i hi' => ?_
    have lt : i+1 < m := by have := mem_range.mp hi'; omega
    rw [feval, right, ite_eq_right lt.ne, ite_eq_left lt]
  have center : f (m-1) = mid m b (h-m) := by
    rw [feval, show m-1+1 = m by omega, right, ite_eq_left rfl]
  have lower : (∑ i ∈ range (m-1), f (m+i)) =
      ∑ i ∈ range (m-1), V m b (i+1) (h-m) := by
    apply reverse_sum
    intro i hi'
    rw [feval, right, ite_eq_right (by omega : m+i+1 ≠ m),
      ite_eq_right (by omega : ¬m+i+1 < m), show 2*m-(m+i+1) = m-1-1-i+1 by omega]
  have hd : delta m h = 2*((h-m:ℕ):ℤ)+1 := by unfold delta; omega
  change (∑ i ∈ range (2*m-1), f i) = _
  rw [cut, first, upper, center, lower, hd, ← paired_sum hm hb (show h-m < m by omega)]
  simp only [colPair, sum_add_distrib]
  omega

private theorem left_column {m b h : ℕ} (hm : 2 ≤ m) (hb : b < 6) (hh : h < m) :
    tailSum m b h = (12*(m:ℤ)-11) * delta m h := by
  have reflect : tailSum m b h = -tailSum m (bar b) (2*m-1-h) := by
    unfold tailSum
    rw [← sum_neg_distrib]
    apply reverse_sum
    intro i hi
    rw [a_opp (m := m) (t := i+1) (s := h) (by omega) (by omega) (by omega),
      show 2*m-(i+1) = 2*m-1-1-i+1 by omega]
  have hd : delta m (2*m-1-h) = -delta m h := by unfold delta; omega
  rw [reflect, right_column (h := 2*m-1-h) hm (bar_lt hb) (by omega) (by omega),
    hd, mul_neg, neg_neg]

/-- Each column retains its top entry and gains the prescribed multiple of `delta`
from the remaining rows. -/
theorem columns {m : ℕ} (hm : 2 ≤ m) : ColRule m := by
  intro b h hb hh
  have peel := sum_range_succ' (fun t => a m b t h) (2*m-1)
  rw [show 2*m-1+1 = 2*m by omega, add_comm] at peel
  unfold C
  rw [peel]
  apply congrArg (a m b 0 h + ·)
  rcases lt_or_ge h m with hl | hr
  · exact left_column hm hb hl
  · exact right_column hm hb hr hh

end Hex.Rh.Short
