import Hex.RhCore

namespace Hex.Rh
open Finset

theorem twice_shade (n b t s : ℕ) : 2 * shade n b t s = 7 + coef b * wave n t s := by
  have hc : coef b % 2 = 1 := by
    unfold coef
    split <;> decide
  have hw : wave n t s = 1 ∨ wave n t s = -1 := by
    simp only [wave, sg]
    split_ifs <;> decide
  unfold shade
  rcases hw with hw | hw <;> simp [hw] <;> omega

private theorem coef_pair (i : ℕ) : coef (Yb i) = -coef (Xb i) := by
  unfold Xb Yb
  rcases show i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 by omega with h | h | h <;>
    rw [h] <;> decide

private theorem wave_symm (n t s : ℕ) : wave n t s = wave n s t := by
  unfold wave
  rw [min_comm t s, Nat.add_comm (t - s)]

-- For even n, the sign change near the end of sg preserves complete pairs.
private theorem sg_pair {n : ℕ} (he : n % 2 = 0) (h : ℕ) (hh : h % 2 = 0) :
    sg n (h+1) = -sg n h := by
  simp only [sg]
  split_ifs <;> omega

private theorem sg_ends {n : ℕ} (hn : 4 ≤ n) (he : n % 2 = 0) :
    sg n (n-1) = sg n 0 := by
  have hfirst : 0 + 2 < n := by omega
  have heven : n % 4 = 0 ∨ n % 4 = 2 := by omega
  rcases heven with h | h
  · have hs : (n - 1) % 4 = 3 := by omega
    simp [sg, h, hs]
  · have hs : (n - 1) % 4 = 1 := by omega
    have ht : ¬ (n - 1 + 2 < n) := by omega
    simp [sg, h, hs, ht, hfirst]

private theorem sum_sg {n : ℕ} (he : n % 2 = 0) : (∑ s ∈ range n, sg n s) = 0 := by
  suffices aux : ∀ k : ℕ, k % 2 = 0 → (∑ s ∈ range k, sg n s) = 0 from aux n he
  intro k
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih _ =>
    intro hk
    have hk' : k % 2 = 0 := by omega
    rw [sum_range_succ, sum_range_succ, ih hk', sg_pair he k hk']
    ring

private theorem wave_one_succ (n s : ℕ) : wave n 1 (s+1) = -sg n s := by
  have hs : 1 ≤ s+1 := by omega
  simp [wave, Nat.sub_eq_zero_of_le hs]

private theorem wave_one_sum {n : ℕ} (hn : 2 ≤ n) (he : n % 2 = 0) :
    (∑ s ∈ range n, wave n 1 s) = sg n (n-1) - sg n 0 := by
  have hn' : n - 1 + 1 = n := by omega
  have htail := sum_range_succ (sg n) (n-1)
  rw [hn', sum_sg he] at htail
  have hfirst : wave n 1 0 = -sg n 0 := by
    simpa [wave] using sg_pair he 0 rfl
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

private theorem diag_diff {n : ℕ} (he : n % 2 = 0) (h : ℕ) (hh : h < n) :
    (∑ t ∈ range (n-h), wave n t (t+h)) -
      (∑ t ∈ range (n-h-1), wave n t (t+(h+1))) = sg n h := by
  rw [diag_sum, diag_sum]
  by_cases hp : h % 2 = 0
  · rw [sg_pair he h hp]
    split_ifs <;> omega
  · split_ifs <;> omega

private theorem wave_row_sum {n : ℕ} (hn : 4 ≤ n) (he : n % 2 = 0) (t : ℕ) (ht : t < 2) :
    (∑ s ∈ range n, wave n t s) = 0 := by
  rcases show t = 0 ∨ t = 1 by omega with rfl | rfl
  · simpa [wave] using sum_sg he
  · rw [wave_one_sum (by omega) he, sg_ends hn he, sub_self]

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

theorem base_row {n : ℕ} (hn : 4 ≤ n) (he : n % 2 = 0) (b t : ℕ) (hb : b < 6) (ht : t < 2) :
    R n (base n) b t = 6 * (n:ℤ)^2 * t + rowTarget n := by
  -- The computation is independent of the bound on the array index.
  have _ := hb
  have hr := twice_R n b t
  rw [wave_row_sum hn he t ht, mul_zero, add_zero] at hr
  have hhalf : 2 * ((n:ℤ) / 2) = n := by omega
  unfold rowTarget
  linarith only [hr, hhalf]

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

private theorem twice_mainSum {n : ℕ} (he : n % 2 = 0) :
    2 * (mainSum n : ℤ) = 3 * (n:ℤ) * (6 * (n:ℤ)^2 + 1) := by
  have hd : 2 ∣ 3*n*(6*n^2+1) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero he) 3) _
  have hm : 2 * mainSum n = 3*n*(6*n^2+1) := Nat.mul_div_cancel' hd
  exact_mod_cast hm

-- In either orientation, the row and column have opposite coefficients,
-- as do the two diagonals. Their lengths differ by one.
private theorem twice_line {n : ℕ} (he : n % 2 = 0) (h : ℕ) (hh : h < n)
    (a b c d : ℕ) (hab : coef b = -coef a) (hcd : coef d = -coef c) :
    2 * (R n (base n) a h + C n (base n) b h +
      P n (base n) c h + Q n (base n) d h) =
      2 * (mainSum n : ℤ) + 5 * (2*(h:ℤ)+1-n) + coef c * sg n h := by
  rw [mul_add, mul_add, mul_add, twice_R, twice_C, twice_P, twice_Q, hab, hcd,
      Nat.cast_sub (show 1 ≤ n-h by omega), Nat.cast_sub hh.le, Nat.cast_one,
      twice_mainSum he, ← diag_diff he h hh]
  ring

theorem base_lines {n : ℕ} (hn : 4 ≤ n) (he : n % 2 = 0) (i h : ℕ) (hi : i < 3) (hh : h < n) :
    2 * low n (base n) i h = 2 * (mainSum n : ℤ) + 5 * (2*(h:ℤ)+1-n) + coef (Xb (i+1)) * sg n h ∧
    2 * high n (base n) i h = 2 * (mainSum n : ℤ) + 5 * (2*(h:ℤ)+1-n) + coef (Yb i) * sg n h := by
  -- The line calculation needs only evenness and h < n, as Xb and Yb reduce i modulo 3.
  have _ := hn
  have _ := hi
  have rev (j : ℕ) : coef (Xb j) = -coef (Yb j) := by rw [coef_pair, neg_neg]
  exact ⟨twice_line he h hh _ _ _ _ (coef_pair i) (coef_pair (i+1)),
         twice_line he h hh _ _ _ _ (rev (i+1)) (rev i)⟩

end Hex.Rh
