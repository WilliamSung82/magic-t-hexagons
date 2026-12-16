import Hex.RhBridgeSlots

/-! The six arrays tile the triangular cells. A low coordinate followed by
a high coordinate identifies the rhombus. The coordinate sum then selects
which of its two arrays contains the cell. -/
namespace Hex.Rh.Bridge

/-- Put the first local coordinate on axis i, cycling the other two. -/
def turn (i : ℕ) (c : Cell) : Cell :=
  if i = 0 then c else if i = 1 then (Z c, X c, Y c) else (Y c, Z c, X c)

def localCell (n b t s : ℕ) : Cell :=
  if b % 2 = 0 then (n - 1 - t, n + s, n - 1 + t - s)
  else (n - 1 - s, n + t, n + s - t)

def cellAt (n : ℕ) (q : Slot) : Cell :=
  turn (q.1 / 2) (localCell n q.1 q.2.1 q.2.2)

private def inside (n : ℕ) (c : Cell) : Prop :=
  X c < 2 * n ∧ Y c < 2 * n ∧ Z c < 2 * n ∧
  (X c + Y c + Z c = 3 * n - 2 ∨ X c + Y c + Z c = 3 * n - 1)

private theorem mem_cells {n : ℕ} {c : Cell} : c ∈ tCells n ↔ inside n c := by
  rw [tCells_eq]
  simp only [tIndices, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.or_eq_true, beq_iff_eq, inside, X, Y, Z]
  constructor
  · rintro ⟨x, hx, y, hy, z, ⟨hz, h⟩, rfl⟩
    exact ⟨hx, hy, hz, h⟩
  · rintro ⟨hx, hy, hz, h⟩
    exact ⟨c.1, hx, c.2.1, hy, c.2.2, ⟨hz, h⟩, rfl⟩

private theorem nodup_cells (n : ℕ) : (tCells n).Nodup := by
  rw [tCells_eq]
  apply List.nodup_flatMap.mpr
  constructor
  · intro x _
    apply List.nodup_flatMap.mpr
    constructor
    · intro y _
      apply List.Nodup.map
      · intro a b h
        exact congrArg Z h
      exact List.nodup_range.filter _
    · apply List.nodup_range.pairwise_of_forall_ne
      intro y _ y' _ hne
      apply List.disjoint_iff_ne.mpr
      intro a ha a' ha'
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨z', _, rfl⟩ := List.mem_map.mp ha'
      exact fun h => hne (congrArg Y h)
  · apply List.nodup_range.pairwise_of_forall_ne
    intro x _ x' _ hne
    apply List.disjoint_iff_ne.mpr
    intro a ha a' ha'
    obtain ⟨y, _, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨y', _, ha'⟩ := List.mem_flatMap.mp ha'
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨z', _, rfl⟩ := List.mem_map.mp ha'
    exact fun h => hne (congrArg X h)

private theorem valid_local {n b t s : ℕ} (ht : t < n) (hs : s < n) :
    inside n (localCell n b t s) ∧
    X (localCell n b t s) < n ∧ n ≤ Y (localCell n b t s) := by
  unfold localCell
  split <;> simp only [inside, X, Y, Z] <;> omega

private theorem valid_turn {n i : ℕ} {c : Cell} (h : inside n c) :
    inside n (turn i c) := by
  unfold turn
  split_ifs <;> simp only [inside, X, Y, Z] at * <;> omega

private theorem turn_inj {n i j : ℕ} {c d : Cell}
    (hi : i < 3) (hj : j < 3)
    (hc : X c < n ∧ n ≤ Y c) (hd : X d < n ∧ n ≤ Y d)
    (he : turn i c = turn j d) : i = j ∧ c = d := by
  rcases c with ⟨x, y, z⟩
  rcases d with ⟨u, v, w⟩
  unfold turn at he
  split_ifs at he <;> simp only [X, Y, Z, Prod.mk.injEq] at * <;> omega

private theorem local_inj {n b t s b' t' s' : ℕ}
    (ht : t < n) (hs : s < n) (ht' : t' < n) (hs' : s' < n)
    (hb : b / 2 = b' / 2) (he : localCell n b t s = localCell n b' t' s') :
    (b, t, s) = (b', t', s') := by
  unfold localCell at he
  split_ifs at he <;> simp only [Prod.mk.injEq] at * <;> omega

private theorem cell_inj {n : ℕ} {q q' : Slot}
    (hq : q ∈ slots n) (hq' : q' ∈ slots n) (he : cellAt n q = cellAt n q') : q = q' := by
  rcases q with ⟨b, t, s⟩
  rcases q' with ⟨b', t', s'⟩
  obtain ⟨hb, ht, hs⟩ := mem_slots.mp hq
  obtain ⟨hb', ht', hs'⟩ := mem_slots.mp hq'
  have ⟨hi, hl⟩ := turn_inj (n := n) (i := b / 2) (j := b' / 2)
    (by omega) (by omega) (valid_local (b := b) ht hs).2 (valid_local (b := b') ht' hs').2 he
  exact local_inj ht hs ht' hs' hi hl

/-- Invert the two orientations once the low-to-high transition is fixed. -/
private theorem slot_of_transition {n i x y z : ℕ}
    (hi : i < 3) (hx : x < n) (hy : n ≤ y) (hy' : y < 2 * n)
    (hsum : x + y + z = 3 * n - 2 ∨ x + y + z = 3 * n - 1) :
    ∃ q ∈ slots n, cellAt n q = turn i (x, y, z) := by
  rcases hsum with h | h
  · refine ⟨(2 * i, n - 1 - x, y - n), mem_slots.mpr (by omega), ?_⟩
    change turn (2 * i / 2) (localCell n (2 * i) (n - 1 - x) (y - n)) = _
    have even : (2 * i) % 2 = 0 := by omega
    rw [show 2 * i / 2 = i by omega, localCell, ite_eq_left even]
    apply congrArg (turn i)
    simp only [Prod.mk.injEq]
    omega
  · refine ⟨(2 * i + 1, y - n, n - 1 - x), mem_slots.mpr (by omega), ?_⟩
    change turn ((2 * i + 1) / 2) (localCell n (2 * i + 1) (y - n) (n - 1 - x)) = _
    have odd : (2 * i + 1) % 2 ≠ 0 := by omega
    rw [show (2 * i + 1) / 2 = i by omega, localCell, ite_eq_right odd]
    apply congrArg (turn i)
    simp only [Prod.mk.injEq]
    omega

private theorem cell_surj {n : ℕ} {c : Cell} (hc : inside n c) :
    ∃ q ∈ slots n, cellAt n q = c := by
  rcases c with ⟨x, y, z⟩
  simp only [inside, X, Y, Z] at hc
  have tr : (x < n ∧ n ≤ y) ∨ (y < n ∧ n ≤ z) ∨ (z < n ∧ n ≤ x) := by omega
  rcases tr with h | h | h
  · exact slot_of_transition (i := 0) (z := z) (by decide) h.1 h.2 hc.2.1 hc.2.2.2
  · exact slot_of_transition (i := 1) (z := x) (by decide) h.1 h.2 hc.2.2.1 (by omega)
  · exact slot_of_transition (i := 2) (z := y) (by decide) h.1 h.2 hc.1 (by omega)

theorem cells_perm (n : ℕ) : ((slots n).toList.map (cellAt n)).Perm (tCells n) := by
  have nd : ((slots n).toList.map (cellAt n)).Nodup :=
    (slots n).nodup_toList.map_on fun _ h _ h' => cell_inj
      (Finset.mem_toList.mp h) (Finset.mem_toList.mp h')
  apply (List.perm_ext_iff_of_nodup nd (nodup_cells n)).mpr
  intro c
  rw [List.mem_map, mem_cells]
  simp only [Finset.mem_toList]
  refine ⟨?_, cell_surj⟩
  rintro ⟨⟨b, t, s⟩, hq, rfl⟩
  obtain ⟨_, ht, hs⟩ := mem_slots.mp hq
  exact valid_turn (i := b / 2) (valid_local (b := b) ht hs).1

end Hex.Rh.Bridge
