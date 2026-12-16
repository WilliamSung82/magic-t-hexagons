import Hex.Short.Core

/-! Signed digit coverage by blocks of six odd magnitudes. -/
namespace Hex.Rh.Short

private def oddDigit (i : Fin 6) : ℤ := 2 * (i.val : ℤ) + 1

private abbrev BothSigns (p : ℤ → Prop) (z : ℤ) := p z ∧ p (-z)

private def Hit (m t : ℕ) (z : ℤ) : Prop :=
  ∃ b s : ℕ, b < 6 ∧ s < 2*m ∧ a m b t s = z

private theorem digit_block {m : ℕ} {z : ℤ}
    (hl : -(12*(m:ℤ)) < z) (hu : z < 12*(m:ℤ)) (ho : z%2 = 1) :
    ∃ (r : ℕ) (i : Fin 6), r < m ∧
      (z = 12*(r:ℤ) + oddDigit i ∨ z = -(12*(r:ℤ) + oddDigit i)) := by
  refine ⟨z.natAbs / 12, ⟨z.natAbs % 12 / 2, by omega⟩, by omega, ?_⟩
  unfold oddDigit
  dsimp only
  omega

private theorem top_hits {m r : ℕ} (hr : r < m) (i : Fin 6) :
    BothSigns (Hit m 0) (12*(r:ℤ) + oddDigit i) := by
  have table : ∀ i : Fin 6, ∃ b : Fin 6, six 11 5 7 3 9 1 b = oddDigit i := by
    decide +kernel
  obtain ⟨b, hb⟩ := table i
  constructor
  · refine ⟨b, m+r, b.isLt, by omega, ?_⟩
    rw [a, ite_eq_left rfl, ite_eq_right (by omega : ¬ m+r < m), Nat.add_sub_cancel_left, top, hb]
  · refine ⟨b, m-1-r, b.isLt, by omega, ?_⟩
    rw [a, ite_eq_left rfl, ite_eq_left (by omega : m-1-r < m), show m-1-(m-1-r) = r by omega, top, hb]

-- The array index on the reflected side can be chosen to undo the bar.
private theorem reflected_hits {m t r : ℕ} (ht : 0 < t) (hr : r < m) (b : Fin 6) :
    Hit m t (right m b t r) ∧ Hit m t (-right m b (2*m-t) r) := by
  constructor
  · refine ⟨b, m+r, b.isLt, by omega, ?_⟩
    rw [a, ite_eq_right ht.ne', ite_eq_right (by omega : ¬ m+r < m), Nat.add_sub_cancel_left]
  · refine ⟨bar b, m-1-r, bar_lt b.isLt, by omega, ?_⟩
    rw [a, ite_eq_right ht.ne', ite_eq_left (by omega : m-1-r < m), bar_bar,
      show m-1-(m-1-r) = r by omega]

private theorem kind_bound (m j : ℕ) : kind m j < 3 := by
  unfold kind
  split <;> omega

private theorem mid_hits {m r : ℕ} (hr : r < m) (i : Fin 6) :
    BothSigns (Hit m m) (12*(r:ℤ) + oddDigit i) := by
  have hits (b : Fin 6) : BothSigns (Hit m m) (mid m b r) := by
    simpa [right, show 2*m-m = m by omega] using
      reflected_hits (by omega : 0 < m) hr b
  by_cases h0 : r = 0
  · have table : ∀ i : Fin 6, ∃ b : Fin 6, L m b = oddDigit i ∨ L m b = -oddDigit i := by
      unfold L
      split <;> decide +kernel
    obtain ⟨b, hb⟩ := table i
    have h := hits b
    simp only [mid, ite_eq_left h0] at h
    rw [h0, Nat.cast_zero, mul_zero, zero_add]
    rcases hb with hb | hb
    · rw [hb] at h
      exact h
    · rw [hb] at h
      exact ⟨neg_neg (oddDigit i) ▸ h.2, h.1⟩
  · have table : ∀ (k : Fin 3) (i : Fin 6), ∃ b : Fin 6, K k b = oddDigit i := by
      decide +kernel
    obtain ⟨b, hb⟩ := table ⟨kind m r, kind_bound m r⟩ i
    rw [← hb]
    simpa only [mid, ite_eq_right h0] using hits b

private theorem uv_hits {m j r : ℕ} (hj : 0 < j) (hjm : j < m) (hr : r < m) (b : Fin 6) :
    Hit m j (U m b j r) ∧ Hit m j (-V m b j r) := by
  simpa only [right, ite_eq_right hjm.ne, ite_eq_left hjm, ite_eq_right (by omega : 2*m-j ≠ m),
    ite_eq_right (by omega : ¬ 2*m-j < m), show 2*m-(2*m-j) = j by omega] using
    reflected_hits hj hr b

private abbrev Entry (v : ℕ → ℤ) (z : ℤ) := ∃ b : Fin 6, v b = z

private theorem ordinary_hits {m j r : ℕ} (hj : 0 < j) (hjm : j < m) (hr : r < m)
    (h0 : r ≠ 0) (hne : r ≠ j) (i : Fin 6) :
    BothSigns (Hit m j) (12*(r:ℤ) + oddDigit i) := by
  have table : ∀ i : Fin 6, Entry N (oddDigit i) ∧ Entry D (oddDigit i) ∧
      Entry E (oddDigit i) := by decide +kernel
  obtain ⟨⟨n, hn⟩, ⟨d, hd⟩, ⟨e, he⟩⟩ := table i
  have hits := uv_hits hj hjm hr
  simp only [U, V, ite_eq_right h0, ite_eq_right hne] at hits
  by_cases hlt : r < j
  · simpa only [ite_eq_left hlt, Fin.val_mk, bar_bar, hn] using
      And.intro (hits n).1 (hits ⟨bar n, bar_lt n.isLt⟩).2
  by_cases hp : (m-r)%2 = 0
  · simpa only [ite_eq_right hlt, ite_eq_left hp, hd, he] using And.intro (hits d).1 (hits e).2
  · simpa only [ite_eq_right hlt, ite_eq_right hp, Fin.val_mk, bar_bar, hd, he] using
      And.intro (hits ⟨bar e, bar_lt e.isLt⟩).1 (hits ⟨bar d, bar_lt d.isLt⟩).2

-- The two exceptional radii are read together, before moving the larger digits.
private abbrev Exchange (k : ℕ) (z : ℤ) :=
  ∃ b : Fin 6, Pv k b = z ∨ Fv k b = z ∨ -Qv k b = z ∨ -Gv k b = z

private theorem exchange_table :
    ∀ (k : Fin 3) (i : Fin 6), BothSigns (Exchange k) (oddDigit i) ∧
      BothSigns (Exchange k) (12 + oddDigit i) := by
  decide +kernel

private theorem shift_neg (j : ℕ) (z : ℤ) : shift j (-z) = -shift j z := by
  unfold shift
  split_ifs <;> omega

private theorem exchange_hits {m j : ℕ} (hj : 0 < j) (hjm : j < m) {d : ℤ}
    (hd : BothSigns (Exchange (kind m j)) d) : BothSigns (Hit m j) (shift j d) := by
  have one {z : ℤ} (hz : Exchange (kind m j) z) : Hit m j (shift j z) := by
    obtain ⟨b, hb⟩ := hz
    have zero := uv_hits hj hjm (hj.trans hjm) b
    have diag := uv_hits hj hjm hjm b
    simp [U, V, hj.ne'] at zero diag
    rcases hb with h | h | h | h
    · rw [← h]
      exact diag.1
    · rw [← h]
      exact zero.1
    · rw [← h, shift_neg]
      exact diag.2
    · rw [← h, shift_neg]
      exact zero.2
  exact ⟨one hd.1, by rw [← shift_neg]; exact one hd.2⟩

private theorem pair_hits {m j r : ℕ} (hj : 0 < j) (hjm : j < m) (hr : r < m) (i : Fin 6) :
    BothSigns (Hit m j) (12*(r:ℤ) + oddDigit i) := by
  have table := exchange_table ⟨kind m j, kind_bound m j⟩ i
  have hd : 1 ≤ oddDigit i ∧ oddDigit i ≤ 11 := by unfold oddDigit; omega
  by_cases h0 : r = 0
  · have hs : shift j (oddDigit i) = 12*(r:ℤ) + oddDigit i := by
      unfold shift
      split_ifs <;> omega
    rw [← hs]
    exact exchange_hits hj hjm table.1
  by_cases heq : r = j
  · have hs : shift j (12 + oddDigit i) = 12*(r:ℤ) + oddDigit i := by
      unfold shift
      split_ifs <;> omega
    rw [← hs]
    exact exchange_hits hj hjm table.2
  exact ordinary_hits hj hjm hr h0 heq i

private theorem first_half {m t : ℕ} (ht : t ≤ m) {z : ℤ}
    (hl : -(12*(m:ℤ)) < z) (hu : z < 12*(m:ℤ)) (ho : z%2 = 1) : Hit m t z := by
  obtain ⟨r, i, hr, hz⟩ := digit_block hl hu ho
  have hits : BothSigns (Hit m t) (12*(r:ℤ) + oddDigit i) := by
    by_cases h0 : t = 0
    · subst t
      exact top_hits hr i
    rcases ht.eq_or_lt with heq | hlt
    · subst t
      exact mid_hits hr i
    exact pair_hits (Nat.pos_of_ne_zero h0) hlt hr i
  rcases hz with rfl | rfl
  · exact hits.1
  · exact hits.2

theorem digits {m : ℕ} (hm : 2 ≤ m) : DigitRule m := by
  intro t ht z hl hu ho
  by_cases h : t ≤ m
  · exact first_half h hl hu ho
  have ht0 : 0 < t := (show 0 < 2 by decide).trans_le (hm.trans (le_of_not_ge h))
  obtain ⟨b, s, hb, hs, ha⟩ := first_half (m := m) (t := 2*m-t) (z := -z)
    (by omega) (by omega) (by omega) (by omega)
  rw [a_opp (by omega : 0 < 2*m-t) (Nat.sub_lt (by omega) ht0) hs,
    show 2*m-(2*m-t) = t by omega] at ha
  exact ⟨bar b, 2*m-1-s, bar_lt hb, by omega, neg_inj.mp ha⟩

end Hex.Rh.Short
