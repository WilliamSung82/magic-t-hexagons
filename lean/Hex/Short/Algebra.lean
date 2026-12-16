import Hex.Short.Core

/-! Reduction of the strip sums to the row and column rules. -/
namespace Hex.Rh.Short
open Finset

-- Split off t = 0 in P. Reversing the remaining indices gives Q in the
-- opposite array, with every entry negated.
private theorem diagonal {m h : ℕ} (hh : h < 2*m) (b : ℕ) :
    P (2*m) (a m) b h + Q (2*m) (a m) (bar b) h = a m b 0 h := by
  have splitP := sum_range_succ' (fun t => a m b t (t+h)) (2*m-h-1)
  rw [show 2*m-h-1+1 = 2*m-h by omega, Nat.zero_add] at splitP
  have tail : (∑ j ∈ range (2*m-h-1), a m b (j+1) (j+1+h)) =
      -Q (2*m) (a m) (bar b) h := by
    unfold Q
    rw [← sum_neg_distrib]
    let rev (j : ℕ) := 2*m - 1 - (j+1+h)
    have pair (j : ℕ) (hj : j ∈ range (2*m-h-1)) :
        a m b (j+1) (j+1+h) = -a m (bar b) (rev j+h+1) (rev j) := by
      have hj' := mem_range.mp hj
      rw [a_opp (m := m) (s := j+1+h) (by omega : 0 < j+1) (by omega) (by omega),
          show 2*m-(j+1) = rev j+h+1 by unfold rev; omega]
    refine sum_bij' (fun j _ => rev j) (fun j _ => rev j) ?_ ?_ ?_ ?_ pair <;>
      simp only [mem_range, rev] <;> intros <;> omega
  unfold P
  rw [splitP, tail]
  ring

-- On a segment of length k with row index u + d*j, the doubled labels
-- consist of an arithmetic progression and the entries of a.
private theorem twice_segment {m b : ℕ} (ht : TwiceRule m) (hb : b < 6)
    (k : ℕ) (t s : ℕ → ℕ) (u d : ℤ)
    (path : ∀ j < k, t j < 2*m ∧ s j < 2*m ∧ (t j : ℤ) = u + d*j) :
    2 * (∑ j ∈ range k, board m b (t j) (s j)) =
      (k:ℤ) * (12*m*(2*u + 1 + d*(k-1)) + 1) +
        ∑ j ∈ range k, a m b (t j) (s j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨htk, hsk, hk⟩ := path k (Nat.lt_succ_self k)
    rw [sum_range_succ, sum_range_succ, mul_add, ih (fun j hj => path j (by omega)),
        ht b _ _ hb htk hsk, hk]
    push_cast
    ring

-- The four progressions sum to 2M − (12m + 1)δ. Only the sums of a
-- depend on the array indices.
private theorem twice_strip {m h r c p q : ℕ} (ht : TwiceRule m) (hh : h < 2*m)
    (hr : r < 6) (hc : c < 6) (hp : p < 6) (hq : q < 6) :
    2 * (R (2*m) (board m) r h + C (2*m) (board m) c h +
         P (2*m) (board m) p h + Q (2*m) (board m) q h) =
      3*(2*(m:ℤ))*(6*(2*(m:ℤ))^2+1) - (12*(m:ℤ)+1)*delta m h +
        (R (2*m) (a m) r h + C (2*m) (a m) c h +
         (P (2*m) (a m) p h + Q (2*m) (a m) q h)) := by
  unfold R C P Q delta
  rw [mul_add, mul_add, mul_add,
      twice_segment ht hr (2*m) (fun _ => h) (fun j => j) h 0 (by intros; omega),
      twice_segment ht hc (2*m) (fun j => j) (fun _ => h) 0 1 (by intros; omega),
      twice_segment ht hp (2*m-h) (fun j => j) (fun j => j+h) 0 1 (by intros; omega),
      twice_segment ht hq (2*m-h-1) (fun j => j+h+1) (fun j => j) (h+1) 1 (by intros; omega),
      Nat.cast_sub (show 1 ≤ 2*m-h by omega), Nat.cast_sub hh.le]
  push_cast
  ring

theorem aligned {m : ℕ} (hm : 2 ≤ m) (ht : TwiceRule m) (hr : RowRule m) (hc : ColRule m) :
    Aligned (2*m) (3*(2*m)*(6*(2*m)^2+1)/2) (board m) := by
  -- The size restriction is needed only to establish the input rules.
  have _ := hm
  rw [show 3*(2*m)*(6*(2*m)^2+1) = 2*(3*m*(6*(2*m)^2+1)) by ring,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  intro i h hi hh
  -- The surviving diagonal entry and the top of the column give 12δ.
  -- Together with the rest of the column this supplies (12m + 1)δ.
  have strip {r c p : ℕ} (br : r < 6) (bc : c < 6) (bp : p < 6)
      (pair : a m p 0 h + a m c 0 h = 12 * delta m h) :
      R (2*m) (board m) r h + C (2*m) (board m) c h +
        P (2*m) (board m) p h + Q (2*m) (board m) (bar p) h =
        ((3*m*(6*(2*m)^2+1) : ℕ) : ℤ) := by
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    rw [twice_strip ht hh br bc bp (bar_lt bp), hr r h br hh, hc c h bc hh, diagonal hh]
    push_cast
    linarith only [pair]
  have x_lt (j : ℕ) : Xb j < 6 := by unfold Xb; omega
  have y_lt (j : ℕ) : Yb j < 6 := by unfold Yb; omega
  have pair := top_pair m i h hi
  constructor
  · simpa only [low, bar_Xb] using
      strip (x_lt i) (y_lt i) (x_lt (i+1)) pair
  · simpa only [high, bar_Yb] using
      strip (y_lt (i+1)) (x_lt (i+1)) (y_lt i) ((add_comm _ _).trans pair)

end Hex.Rh.Short
