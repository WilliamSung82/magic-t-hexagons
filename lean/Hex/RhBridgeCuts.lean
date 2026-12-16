import Hex.RhDef

/-! Intersections of a line with a single square array.
Reindex each nonempty shape by the free row or column coordinate. -/
namespace Hex.Rh.Bridge
open Finset

def cut (n : ℕ) (F : Board) (b : ℕ) (f : ℕ → ℕ → ℕ) (j : ℕ) : ℤ :=
  ∑ p ∈ range n ×ˢ range n, if f p.1 p.2 = j then F b p.1 p.2 else 0

variable {n j h : ℕ} {F : Board} {b : ℕ} {f : ℕ → ℕ → ℕ}

private theorem cut_empty (he : ∀ t s, t < n → s < n → f t s ≠ j) :
    cut n F b f j = 0 := by
  unfold cut
  apply sum_eq_zero
  rintro ⟨t, s⟩ hp
  simp only [mem_product, mem_range] at hp
  exact ite_eq_right (he t s hp.1 hp.2)

/-- The parameter k enumerates a cut with coordinates (u k, v k).
The function w recovers k from a point of the cut. -/
private theorem reindex (len : ℕ) (u v : ℕ → ℕ) (w : ℕ → ℕ → ℕ)
    (into : ∀ k < len, u k < n ∧ v k < n ∧ f (u k) (v k) = j ∧ w (u k) (v k) = k)
    (onto : ∀ t s, t < n → s < n → f t s = j →
      w t s < len ∧ u (w t s) = t ∧ v (w t s) = s) :
    cut n F b f j = ∑ k ∈ range len, F b (u k) (v k) := by
  unfold cut
  rw [← sum_filter]
  symm
  apply sum_nbij' (fun k => (u k, v k)) (fun p => w p.1 p.2)
  · intro k hk
    obtain ⟨hu, hv, he, _⟩ := into k (mem_range.mp hk)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hu, mem_range.mpr hv⟩, he⟩
  · rintro ⟨t, s⟩ hp
    simp only [mem_filter, mem_product, mem_range] at hp
    exact mem_range.mpr (onto t s hp.1.1 hp.1.2 hp.2).1
  · intro k hk
    exact (into k (mem_range.mp hk)).2.2.2
  · rintro ⟨t, s⟩ hp
    simp only [mem_filter, mem_product, mem_range] at hp
    obtain ⟨_, hu, hv⟩ := onto t s hp.1.1 hp.1.2 hp.2
    exact Prod.ext hu hv
  · intro k _
    rfl

private theorem cut_R (hh : h < n) (he : ∀ t s, t < n → s < n → (f t s = j ↔ t = h)) :
    cut n F b f j = R n F b h := by
  apply reindex n (fun _ => h) id (fun _ s => s)
  · intro k hk
    exact ⟨hh, hk, (he h k hh hk).mpr rfl, rfl⟩
  · intro t s ht hs e
    exact ⟨hs, ((he t s ht hs).mp e).symm, rfl⟩

private theorem cut_C (hh : h < n) (he : ∀ t s, t < n → s < n → (f t s = j ↔ s = h)) :
    cut n F b f j = C n F b h := by
  apply reindex n id (fun _ => h) (fun t _ => t)
  · intro k hk
    exact ⟨hk, hh, (he k h hk hh).mpr rfl, rfl⟩
  · intro t s ht hs e
    exact ⟨ht, rfl, ((he t s ht hs).mp e).symm⟩

private theorem cut_P (he : ∀ t s, t < n → s < n → (f t s = j ↔ s = t + h)) :
    cut n F b f j = P n F b h := by
  apply reindex (n - h) (fun t => t) (fun t => t + h) (fun t _ => t)
  · intro k hk
    have ht : k < n := by omega
    have hs : k + h < n := by omega
    exact ⟨ht, hs, (he k (k + h) ht hs).mpr rfl, rfl⟩
  · intro t s ht hs e
    have eq := (he t s ht hs).mp e
    exact ⟨by omega, rfl, eq.symm⟩

private theorem cut_Q (he : ∀ t s, t < n → s < n → (f t s = j ↔ t = s + h + 1)) :
    cut n F b f j = Q n F b h := by
  apply reindex (n - h - 1) (fun s => s + h + 1) (fun s => s) (fun _ s => s)
  · intro k hk
    have ht : k + h + 1 < n := by omega
    have hs : k < n := by omega
    exact ⟨ht, hs, (he (k + h + 1) k ht hs).mpr rfl, rfl⟩
  · intro t s ht hs e
    have eq := (he t s ht hs).mp e
    exact ⟨by omega, eq.symm, rfl⟩

/-- The cut by the first, second or third local coordinate of rhombus i. -/
def firstCut (n : ℕ) (F : Board) (i j : ℕ) : ℤ :=
  cut n F (Xb i) (fun t _ => n - 1 - t) j +
  cut n F (Yb i) (fun _ s => n - 1 - s) j

def secondCut (n : ℕ) (F : Board) (i j : ℕ) : ℤ :=
  cut n F (Xb i) (fun _ s => n + s) j +
  cut n F (Yb i) (fun t _ => n + t) j

def thirdCut (n : ℕ) (F : Board) (i j : ℕ) : ℤ :=
  cut n F (Xb i) (fun t s => n - 1 + t - s) j +
  cut n F (Yb i) (fun t s => n + s - t) j

/-- Globally, axis i is the first axis in rhombus i, the third in i+1,
and the second in i+2. -/
def around (n : ℕ) (F : Board) (i j : ℕ) : ℤ :=
  firstCut n F i j + thirdCut n F (i + 1) j + secondCut n F (i + 2) j

theorem around_low (F : Board) (i : ℕ) (hh : h < n) :
    around n F i (n - 1 - h) = low n F i h := by
  unfold around firstCut secondCut thirdCut low
  rw [cut_R hh, cut_C hh, cut_P (h := h), cut_Q (h := h), cut_empty, cut_empty]
  · simp only [add_zero, add_assoc]
  all_goals
    intro t s ht hs
    omega

theorem around_high (F : Board) (i : ℕ) (hh : h < n) :
    around n F i (n + h) = high n F (i + 1) h := by
  unfold around firstCut secondCut thirdCut high
  rw [cut_empty, cut_empty, cut_Q (h := h), cut_P (h := h), cut_C hh, cut_R hh]
  · simp only [zero_add]
    ac_rfl
  all_goals
    intro t s ht hs
    omega

end Hex.Rh.Bridge
