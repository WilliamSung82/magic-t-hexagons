import Hex.RhCore
import Hex.RhBase

namespace Hex.Rh
open Finset

/-! The first two rows use the supplied permutations. Every remaining
block of six labels is unchanged, with its order determined by the wave. -/

private theorem coef_exists (c : ℤ) (h₁ : -5 ≤ c) (h₂ : c ≤ 5) (ho : c % 2 = 1) :
    ∃ b : ℕ, b < 6 ∧ coef b = c := by
  have hc : c = -5 ∨ c = 5 ∨ c = 3 ∨ c = -3 ∨ c = 1 ∨ c = -1 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide, rfl⟩
  · exact ⟨1, by decide, rfl⟩
  · exact ⟨2, by decide, rfl⟩
  · exact ⟨3, by decide, rfl⟩
  · exact ⟨4, by decide, rfl⟩
  · exact ⟨5, by decide, rfl⟩

private theorem shade_exists (n t s : ℕ) (r : ℤ) (h₁ : 1 ≤ r) (h₂ : r ≤ 6) :
    ∃ b : ℕ, b < 6 ∧ shade n b t s = r := by
  have hw : wave n t s = 1 ∨ wave n t s = -1 := by
    unfold wave sg
    split_ifs <;> decide
  obtain ⟨b, hb, hc⟩ : ∃ b : ℕ, b < 6 ∧ coef b = (2*r-7) * wave n t s := by
    apply coef_exists
    all_goals rcases hw with h | h <;> simp [h]
    all_goals omega
  refine ⟨b, hb, ?_⟩
  rcases hw with h | h <;> simp [shade, hc, h]

theorem patched_covers {n : ℕ} (hn : 2 ≤ n) (U V : ℕ → ℕ → ℤ)
  (hu : ∀ v : ℕ, 1 ≤ v → v ≤ 6*n → ∃ b h : ℕ, b < 6 ∧ h < n ∧ U b h = (v:ℤ))
  (hv : ∀ v : ℕ, 1 ≤ v → v ≤ 6*n → ∃ b h : ℕ, b < 6 ∧ h < n ∧ V b h = (v:ℤ)) :
  Covers n (patched n U V) := by
  intro v h₁ h₂
  by_cases hU : v ≤ 6*(n:ℤ)
  · obtain ⟨b, s, hb, hs, hu'⟩ := hu v.toNat (by omega) (by omega)
    refine ⟨b, 0, s, hb, by omega, hs, ?_⟩
    change U b s = v
    omega
  by_cases hV : v ≤ 12*(n:ℤ)
  · obtain ⟨b, s, hb, hs, hv'⟩ := hv (v - 6*(n:ℤ)).toNat (by omega) (by omega)
    refine ⟨b, 1, s, hb, by omega, hs, ?_⟩
    change 6*(n:ℤ) + V b s = v
    omega
  -- Write v - 1 = 6 * (n * t + s) + (r - 1).
  let k := (v - 1) / 6
  let t := k / (n:ℤ)
  let s := k % (n:ℤ)
  let r := (v - 1) % 6 + 1
  have hn' : 0 < (n:ℤ) := by omega
  have ht : 2 ≤ t := (Int.le_ediv_iff_mul_le hn').mpr (by unfold k; omega)
  have ht' : t < (n:ℤ) := Int.ediv_lt_of_lt_mul hn' (by rw [← pow_two]; unfold k; omega)
  have hs : 0 ≤ s := Int.emod_nonneg k (ne_of_gt hn')
  have hs' : s < (n:ℤ) := Int.emod_lt_of_pos k hn'
  obtain ⟨b, hb, hr⟩ := shade_exists n t.toNat s.toNat r (by unfold r; omega) (by unfold r; omega)
  refine ⟨b, t.toNat, s.toNat, hb, by omega, by omega, ?_⟩
  rw [patched, ite_eq_right (by omega), ite_eq_right (by omega), base, hr,
    Int.toNat_of_nonneg (by omega : 0 ≤ t), Int.toNat_of_nonneg hs]
  have hk : (n:ℤ)*t + s = k := Int.mul_ediv_add_emod k n
  have hv' : 6*k + r = v := by unfold k r; omega
  linarith only [hk, hv']

/-! Row 1 contributes a single correction to any sum starting there,
including the empty sum when the next column is out of range. -/

private theorem patch_tail {n m : ℕ} (U V : ℕ → ℕ → ℤ) (b : ℕ) (s : ℕ → ℕ)
    (hs : 0 < m ↔ s 0 < n) :
    (∑ t ∈ range m, patched n U V b (t+1) (s t)) =
    (∑ t ∈ range m, base n b (t+1) (s t)) + correction n V b (s 0) := by
  cases m with
  | zero =>
    have h₀ : ¬ s 0 < n := by omega
    simp [correction, h₀]
  | succ m =>
    have h₀ := hs.mp (Nat.succ_pos m)
    rw [sum_range_succ', sum_range_succ' (fun t => base n b (t+1) (s t))]
    simp [patched, base, correction, h₀]
    ring

private theorem patch_sum {n m : ℕ} (U V : ℕ → ℕ → ℤ) (b : ℕ) (s : ℕ → ℕ)
    (hm : 0 < m) (hs : 1 < m ↔ s 1 < n) :
    (∑ t ∈ range m, patched n U V b t (s t)) =
    (∑ t ∈ range m, base n b t (s t)) +
      (U b (s 0) - base n b 0 (s 0)) + correction n V b (s 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [sum_range_succ', sum_range_succ' (fun t => base n b t (s t)),
    patch_tail (n := n) (m := k) U V b (fun t => s (t+1)) (by simpa using hs)]
  simp only [patched, ↓reduceIte]
  ring

private theorem patch_C {n : ℕ} (hn : 4 ≤ n) (U V : ℕ → ℕ → ℤ) (b h : ℕ) (hh : h < n) :
    C n (patched n U V) b h = C n (base n) b h +
      (U b h - base n b 0 h) + correction n V b h :=
  patch_sum (n := n) (m := n) U V b (fun _ => h) (by omega) (by omega)

private theorem patch_P {n : ℕ} (U V : ℕ → ℕ → ℤ) (b h : ℕ) (hh : h < n) :
    P n (patched n U V) b h = P n (base n) b h +
      (U b h - base n b 0 h) + correction n V b (h+1) := by
  simpa only [P, Nat.zero_add, Nat.one_add, Nat.succ_eq_add_one] using
    patch_sum (n := n) (m := n-h) U V b (fun t => t+h) (by omega) (by omega)

private theorem patch_Q {n : ℕ} (hn : 4 ≤ n) (U V : ℕ → ℕ → ℤ) (b h : ℕ) :
    Q n (patched n U V) b h = Q n (base n) b h +
      (if h = 0 then correction n V b 0 else 0) := by
  by_cases h₀ : h = 0
  · subst h
    simpa [Q] using patch_tail (n := n) (m := n-1) U V b (fun s => s) (by omega)
  · rw [ite_eq_right h₀, add_zero]
    apply sum_congr rfl
    intro s _
    rw [patched, ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem patch_R {n : ℕ} (U V : ℕ → ℕ → ℤ) (A : ℕ → ℤ) (b h : ℕ)
    (hu : (∑ s ∈ range n, U b s) = rowTarget n + A b)
    (hv : (∑ s ∈ range n, V b s) = rowTarget n)
    (hr : ∀ t : ℕ, t < 2 → R n (base n) b t = 6 * (n:ℤ)^2 * t + rowTarget n) :
    R n (patched n U V) b h = R n (base n) b h + (if h = 0 then A b else 0) := by
  match h with
  | 0 =>
    rw [hr 0 (by decide)]
    simp [R, patched, hu]
  | 1 =>
    rw [hr 1 (by decide)]
    simp [R, patched, sum_add_distrib, hv]
    ring
  | _+2 => simp [R, patched]

private theorem twice_base_zero (n b h : ℕ) :
    2 * base n b 0 h = 12*(h:ℤ) + 7 + coef b * sg n h := by
  have hs := twice_shade n b 0 h
  simp [wave] at hs
  simp only [base, Nat.cast_zero, mul_zero, zero_add]
  linarith only [hs]

theorem patched_aligned {n : ℕ} (hn : 4 ≤ n) (he : n % 2 = 0)
  (U V : ℕ → ℕ → ℤ) (A : ℕ → ℤ)
  (hu : ∀ b < 6, (∑ h ∈ range n, U b h) = rowTarget n + A b)
  (hv : ∀ b < 6, (∑ h ∈ range n, V b h) = rowTarget n)
  (hp : ∀ i h : ℕ, i < 3 → h < n → patchAt n U V A i h) :
  Aligned n (mainSum n) (patched n U V) := by
  intro i h hi hh
  obtain ⟨blo, bhi⟩ := base_lines hn he i h hi hh
  obtain ⟨plo, phi⟩ := hp i h hi hh
  have hx := twice_base_zero n (Xb (i+1)) h
  have hy := twice_base_zero n (Yb i) h
  have hr (b : ℕ) (hb : b < 6) := patch_R U V A b h (hu b hb) (hv b hb)
    (fun t ht => base_row hn he b t hb ht)
  -- Separate the two contributions at h = 0 from the row and the short diagonal.
  have h₀ (a d : ℤ) : (if h = 0 then 2*(a+d) else 0) =
      2*((if h = 0 then a else 0) + (if h = 0 then d else 0)) := by
    split <;> simp
  rw [h₀] at plo phi
  unfold low at blo ⊢
  unfold high at bhi ⊢
  constructor
  · rw [hr (Xb i) (by unfold Xb; omega), patch_C hn U V _ h hh, patch_P U V _ h hh,
      patch_Q hn U V]
    linarith only [blo, plo, hx, hy]
  · rw [hr (Yb (i+1)) (by unfold Yb; omega), patch_C hn U V _ h hh, patch_P U V _ h hh,
      patch_Q hn U V]
    linarith only [bhi, phi, hx, hy]

end Hex.Rh
