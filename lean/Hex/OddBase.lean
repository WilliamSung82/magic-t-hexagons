import Hex.OddCore

namespace Hex.Rh.OddT
open Finset

theorem wave_eq_one_or_neg_one (n t s : ℕ) : wave n t s = 1 ∨ wave n t s = -1 := by
  unfold wave sg
  split_ifs <;> decide

theorem twice_shade (n b t s : ℕ) : 2 * shade n b t s = 7 + coef b * wave n t s := by
  have hc : coef b % 2 = 1 := by
    unfold coef
    split <;> decide
  unfold shade
  rcases wave_eq_one_or_neg_one n t s with hw | hw <;> simp [hw] <;> omega

private theorem coef_pair (i : ℕ) : coef (Yb i) = -coef (Xb i) := by
  unfold Xb Yb
  rcases show i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 by omega with h | h | h <;>
    rw [h] <;> decide

private theorem wave_symm (n t s : ℕ) : wave n t s = wave n s t := by
  unfold wave
  rw [min_comm t s, Nat.add_comm (t - s)]

-- The sign at zero stands alone. For odd n the pairs are (1,2), (3,4), ...
private theorem sg_pair {n : ℕ} (he : n % 2 = 1) (h : ℕ) (hh : h % 2 = 1) :
    sg n (h+1) = -sg n h := by
  unfold sg
  split_ifs <;> omega

private theorem sum_sg {n : ℕ} (he : n % 2 = 1) : (∑ s ∈ range n, sg n s) = 1 := by
  suffices aux : ∀ k : ℕ, k % 2 = 1 → (∑ s ∈ range k, sg n s) = 1 from aux n he
  intro k
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp [sg]
  | more k ih _ =>
    intro hk
    have hk' : k % 2 = 1 := by omega
    rw [sum_range_succ, sum_range_succ, ih hk', sg_pair he k hk']
    ring

private theorem wave_one_succ (n s : ℕ) : wave n 1 (s+1) = -sg n s := by
  have hs : 1 ≤ s+1 := by omega
  simp [wave, Nat.sub_eq_zero_of_le hs]

-- Row one starts at sg n 1 and negates all but the last sign.
-- That last sign is 1, so the negated prefix sums to zero.
private theorem wave_one_sum {n : ℕ} (he : n % 2 = 1) :
    (∑ s ∈ range n, wave n 1 s) = sg n 1 := by
  have hn' : n - 1 + 1 = n := by omega
  have hlast : sg n (n-1) = 1 := by
    unfold sg
    split_ifs <;> omega
  have htail := sum_range_succ (sg n) (n-1)
  rw [hn', sum_sg he, hlast] at htail
  have hfirst : wave n 1 0 = sg n 1 := by simp [wave]
  have hsum := sum_range_succ' (wave n 1) (n-1)
  rw [hn'] at hsum
  rw [hsum, hfirst]
  simp only [wave_one_succ, sum_neg_distrib]
  omega

private theorem diag_sum (n h k : ℕ) :
    (∑ t ∈ range k, wave n t (t+h)) = if k % 2 = 0 then 0 else sg n h := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hw : wave n k (k+h) = (if k % 2 = 0 then 1 else -1) * sg n h := by
      have hk : k ≤ k+h := by omega
      simp [wave, Nat.sub_eq_zero_of_le hk]
    rw [sum_range_succ, ih, hw]
    split_ifs <;> simp only [one_mul, neg_one_mul] <;> omega

private theorem diag_diff {n : ℕ} (he : n % 2 = 1) (h : ℕ) (hh : h < n) :
    (∑ t ∈ range (n-h), wave n t (t+h)) -
      (∑ t ∈ range (n-h-1), wave n t (t+(h+1))) = sg n h := by
  rw [diag_sum, diag_sum]
  by_cases hp : h % 2 = 1
  · rw [sg_pair he h hp]
    split_ifs <;> omega
  · split_ifs <;> omega

private theorem wave_row_sum {n : ℕ} (he : n % 2 = 1) (t : ℕ) (ht : t < 2) :
    (∑ s ∈ range n, wave n t s) = sg n t := by
  rcases show t = 0 ∨ t = 1 by omega with rfl | rfl
  · simpa [wave, show sg n 0 = 1 by rfl] using sum_sg he
  · exact wave_one_sum he

-- Along each row, column or diagonal the leading terms form an arithmetic
-- progression. Doubling removes the division in shade.
private theorem sum_affine (k : ℕ) (f g : ℕ → ℤ) (a d c : ℤ)
    (hf : ∀ j : ℕ, 2 * f j = a + 2 * d * j + c * g j) :
    2 * (∑ j ∈ range k, f j) =
      (k:ℤ) * (a + d * ((k:ℤ) - 1)) + c * (∑ j ∈ range k, g j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ, mul_add, ih, hf]
    push_cast
    ring

private theorem twice_R (n b h : ℕ) :
    2 * R n (base n) b h =
      (n:ℤ) * (12 * (n:ℤ) * h + 7 + 6 * ((n:ℤ) - 1)) +
      coef b * (∑ s ∈ range n, wave n h s) := by
  apply sum_affine n (base n b h) (wave n h) (12 * (n:ℤ) * h + 7) 6 (coef b)
  intro s
  simp only [base, mul_add, twice_shade]
  ring

theorem base_row {n : ℕ} (he : n % 2 = 1) (b t : ℕ) (ht : t < 2) :
    R n (base n) b t = 6 * (n:ℤ)^2 * t + rowTarget n +
      (if t = 0 then adjU b else adjV n b) := by
  have hr := twice_R n b t
  rw [wave_row_sum he t ht] at hr
  have hhalf : 2 * ((n:ℤ) / 2) = (n:ℤ) - 1 := by omega
  have hd : 2 * (R n (base n) b t - (6 * (n:ℤ)^2 * t + rowTarget n)) =
      1 + coef b * sg n t := by
    unfold rowTarget
    linarith only [hr, hhalf]
  have hadj : (if t = 0 then adjU b else adjV n b) = (1 + coef b * sg n t) / 2 := by
    rcases show t = 0 ∨ t = 1 by omega with rfl | rfl
    · simp [adjU, sg]
    · rfl
  rw [hadj]
  omega

private theorem twice_C (n b h : ℕ) :
    2 * C n (base n) b h =
      (n:ℤ) * (12 * (h:ℤ) + 7 + 6 * (n:ℤ) * ((n:ℤ) - 1)) +
      coef b * (∑ t ∈ range n, wave n h t) := by
  apply sum_affine n (fun t => base n b t h) (wave n h) (12 * (h:ℤ) + 7) (6 * n) (coef b)
  intro t
  simp only [base, mul_add, twice_shade]
  rw [wave_symm n t h]
  ring

private theorem twice_P (n b h : ℕ) :
    2 * P n (base n) b h =
      ((n-h : ℕ) : ℤ) * (12 * (h:ℤ) + 7 + (6 * (n:ℤ) + 6) * (((n-h : ℕ) : ℤ) - 1)) +
      coef b * (∑ t ∈ range (n-h), wave n t (t+h)) := by
  apply sum_affine (n-h) (fun t => base n b t (t+h)) (fun t => wave n t (t+h))
    (12 * (h:ℤ) + 7) (6 * n + 6) (coef b)
  intro t
  simp only [base, Nat.cast_add, mul_add, twice_shade]
  ring

private theorem twice_Q (n b h : ℕ) :
    2 * Q n (base n) b h =
      ((n-h-1 : ℕ) : ℤ) * (12 * (n:ℤ) * ((h:ℤ)+1) + 7 +
        (6 * (n:ℤ) + 6) * (((n-h-1 : ℕ) : ℤ) - 1)) +
      coef b * (∑ s ∈ range (n-h-1), wave n s (s+(h+1))) := by
  apply sum_affine (n-h-1) (fun s => base n b (s+h+1) s) (fun s => wave n s (s+(h+1)))
    (12 * (n:ℤ) * ((h:ℤ)+1) + 7) (6 * n + 6) (coef b)
  intro s
  simp only [base, Nat.cast_add, Nat.cast_one, mul_add, twice_shade]
  rw [wave_symm n (s+h+1) s, Nat.add_assoc s h 1]
  ring

-- In either orientation, the row and column have opposite coefficients,
-- as do the two diagonals. Their lengths differ by one.
private theorem twice_line {n : ℕ} (he : n % 2 = 1) (h : ℕ) (hh : h < n)
    (a b c d : ℕ) (hab : coef b = -coef a) (hcd : coef d = -coef c) :
    2 * (R n (base n) a h + C n (base n) b h +
      P n (base n) c h + Q n (base n) d h) =
      goal n + 5 * (2*(h:ℤ)+1-n) + coef c * sg n h := by
  rw [mul_add, mul_add, mul_add, twice_R, twice_C, twice_P, twice_Q, hab, hcd,
      Nat.cast_sub (show 1 ≤ n-h by omega), Nat.cast_sub hh.le, Nat.cast_one,
      goal, ← diag_diff he h hh]
  ring

theorem base_lines {n : ℕ} (he : n % 2 = 1) (i h : ℕ) (hh : h < n) :
    2 * low n (base n) i h = goal n + 5 * (2*(h:ℤ)+1-n) + coef (Xb (i+1)) * sg n h ∧
    2 * high n (base n) i h = goal n + 5 * (2*(h:ℤ)+1-n) + coef (Yb i) * sg n h := by
  have rev (j : ℕ) : coef (Xb j) = -coef (Yb j) := by rw [coef_pair, neg_neg]
  exact ⟨twice_line he h hh _ _ _ _ (coef_pair i) (coef_pair (i+1)),
         twice_line he h hh _ _ _ _ (rev (i+1)) (rev i)⟩

end Hex.Rh.OddT
