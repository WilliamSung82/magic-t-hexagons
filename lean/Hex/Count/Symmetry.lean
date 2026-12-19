import Hex.Count.Base

/-! Board symmetries and the number of congruence classes of labelled solutions. -/
namespace Hex.Count
open scoped Classical
noncomputable section

/-- Permute the axes and optionally reverse all three coordinates together. -/
abbrev Symmetry := Equiv.Perm Axis × Bool

namespace Symmetry

variable {n M : ℕ}

private theorem axes (a : Axis) : a = 0 ∨ a = 1 ∨ a = 2 :=
  (by decide : ∀ i : Axis, i = 0 ∨ i = 1 ∨ i = 2) a

private theorem sum_axes (f : Axis → ℕ) : (∑ a, f a) = f 0 + f 1 + f 2 := by
  rw [show (Finset.univ : Finset Axis) = {0,1,2} by decide]
  simp [show (0 : Axis) ≠ 1 by decide, show (0 : Axis) ≠ 2 by decide,
    show (1 : Axis) ≠ 2 by decide, Nat.add_assoc]

private theorem mem_board (x : Cell) :
    x ∈ (tCells n).toFinset ↔
      (∀ a : Axis, coord x a < 2*n) ∧
      ((∑ a, coord x a) = 3*n-2 ∨ (∑ a, coord x a) = 3*n-1) := by
  obtain ⟨x,y,z⟩ := x
  rw [sum_axes]
  have h : (∀ a : Axis, coord (x,y,z) a < 2*n) ↔
      x < 2*n ∧ y < 2*n ∧ z < 2*n := by
    constructor
    · exact fun h => ⟨h 0, h 1, h 2⟩
    · rintro ⟨hx,hy,hz⟩ a
      rcases axes a with rfl | rfl | rfl
      · exact hx
      · exact hy
      · exact hz
  rw [h]
  change (x,y,z) ∈ (tCells n).toFinset ↔ _ ∧ (x+y+z = 3*n-2 ∨ x+y+z = 3*n-1)
  simp [tCells_eq, tIndices, and_assoc]

def rev (n : ℕ) (b : Bool) (i : ℕ) := if b then 2*n-1-i else i

private theorem rev_lt (b : Bool) {i : ℕ} (hi : i < 2*n) : rev n b i < 2*n := by
  cases b <;> simp only [rev, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem rev_rev (b : Bool) {i : ℕ} (hi : i < 2*n) : rev n b (rev n b i) = i := by
  cases b
  · rfl
  · simp only [rev, ↓reduceIte]
    omega

private def triple (f : Axis → ℕ) : Cell := (f 0, f 1, f 2)

private theorem coord_triple (f : Axis → ℕ) (a : Axis) : coord (triple f) a = f a := by
  rcases axes a with rfl | rfl | rfl <;> rfl

private theorem sum_rev (b : Bool) (f : Axis → ℕ) (hf : ∀ a, f a < 2*n) :
    (∑ a, rev n b (f a)) = if b then 3*(2*n-1) - ∑ a, f a else ∑ a, f a := by
  cases b
  · rfl
  · rw [sum_axes, sum_axes f]
    have := hf 0
    have := hf 1
    have := hf 2
    simp only [rev, ↓reduceIte]
    omega

/-- Output coordinate a reads input coordinate s.1 a. -/
def move (s : Symmetry) (x : Point n) : Point n :=
  ⟨triple (fun a => rev n s.2 (coord x.val (s.1 a))), by
    obtain ⟨hb,hs⟩ := (mem_board x.val).mp x.property
    apply (mem_board _).mpr
    simp only [coord_triple]
    refine ⟨fun a => rev_lt _ (hb _), ?_⟩
    rw [sum_rev _ _ (fun a => hb (s.1 a)), Equiv.sum_comp s.1 (coord x.val)]
    have := hb 0
    split <;> omega⟩

theorem coord_move (s : Symmetry) (x : Point n) (a : Axis) :
    coord (s.move x).val a = rev n s.2 (coord x.val (s.1 a)) :=
  coord_triple _ a

private theorem point_ext {x y : Point n} (h : ∀ a, coord x.val a = coord y.val a) : x = y :=
  Subtype.ext (Prod.ext (h 0) (Prod.ext (h 1) (h 2)))

private def inverse (s : Symmetry) : Symmetry := (s.1.symm, s.2)

private theorem undo (s : Symmetry) (x : Point n) : s.inverse.move (s.move x) = x := by
  apply point_ext
  intro a
  simp only [coord_move, inverse, Equiv.apply_symm_apply]
  exact rev_rev _ (((mem_board x.val).mp x.property).1 a)

def pointEquiv (s : Symmetry) (n : ℕ) : Equiv.Perm (Point n) where
  toFun := s.move
  invFun := s.inverse.move
  left_inv := undo s
  right_inv := undo s.inverse

private theorem compose (s t : Symmetry) (x : Point n) :
    s.move (t.move x) = move (s.1.trans t.1, s.2.xor t.2) x := by
  apply point_ext
  intro a
  simp only [coord_move, Equiv.trans_apply]
  have hb := ((mem_board x.val).mp x.property).1 (t.1 (s.1 a))
  cases s.2 <;> cases t.2 <;> first | rfl | exact rev_rev true hb

theorem balanced (s : Symmetry) {f : Point n → Label n} (h : Balanced M f) :
    Balanced M (f ∘ s.move) := by
  intro a i
  let j : Fin (2*n) := ⟨rev n s.2 i.val, rev_lt _ i.isLt⟩
  rw [← h (s.1.symm a) j]
  apply Fintype.sum_equiv (s.pointEquiv n)
  intro x
  have he : coord (s.move x).val (s.1.symm a) = j.val ↔ coord x.val a = i.val := by
    rw [coord_move, Equiv.apply_symm_apply]
    change rev n s.2 (coord x.val a) = rev n s.2 i.val ↔ _
    constructor
    · intro h'
      have h'' := congrArg (rev n s.2) h'
      rwa [rev_rev _ (((mem_board x.val).mp x.property).1 a), rev_rev _ i.isLt] at h''
    · exact fun h' => congrArg _ h'
  change _ = if coord (s.move x).val (s.1.symm a) = j.val then (f (s.move x)).val + 1 else 0
  simp only [he, Function.comp_apply]

/-- Pull a labelling back along a symmetry of the board. -/
def act (s : Symmetry) (f : Solutions n M) : Solutions n M :=
  ⟨f.val ∘ s.move, f.property.1.comp (s.pointEquiv n).bijective, s.balanced f.property.2⟩

private def anchor (hn : 2 ≤ n) : Point n :=
  ⟨(0,n-1,2*n-1), by
    simp [tCells_eq, tIndices]
    omega⟩

private theorem anchor_inj (hn : 2 ≤ n) : Function.Injective (coord (anchor hn).val) := by
  intro a b
  rcases axes a with rfl | rfl | rfl <;> rcases axes b with rfl | rfl | rfl <;>
    simp [coord, anchor, X, Y, Z] <;> omega

private theorem anchor_sum (hn : 2 ≤ n) (s : Symmetry) :
    (∑ a, coord (s.move (anchor hn)).val a) = if s.2 then 3*n-1 else 3*n-2 := by
  have hb := ((mem_board _).mp (anchor hn).property).1
  simp only [coord_move]
  rw [sum_rev _ _ (fun a => hb (s.1 a)), Equiv.sum_comp s.1 (coord (anchor hn).val), sum_axes]
  change (if s.2 then 3*(2*n-1) - (0 + (n-1) + (2*n-1)) else 0 + (n-1) + (2*n-1)) = _
  split <;> omega

/-- The sum at the anchor detects reversal, then its distinct entries detect the permutation. -/
theorem free (hn : 2 ≤ n) (f : Solutions n M) : Function.Injective (fun s : Symmetry => s.act f) := by
  intro s t h
  have hx : s.move (anchor hn) = t.move (anchor hn) :=
    f.property.1.1 (congrFun (congrArg Subtype.val h) (anchor hn))
  have hb : s.2 = t.2 := by
    have he := congrArg (fun x : Point n => ∑ a, coord x.val a) hx
    rw [anchor_sum, anchor_sum] at he
    cases hs : s.2 <;> cases ht : t.2 <;> simp [hs, ht] at he ⊢ <;> omega
  refine Prod.ext (Equiv.ext fun a => ?_) hb
  have he := congrArg (fun x : Point n => coord x.val a) hx
  rw [coord_move, coord_move, hb] at he
  have hr := congrArg (rev n t.2) he
  have hlt := ((mem_board _).mp (anchor hn).property).1
  rw [rev_rev _ (hlt _), rev_rev _ (hlt _)] at hr
  exact anchor_inj hn hr

/-- Two solutions are congruent if one is the pullback of the other. -/
def congruence (n M : ℕ) : Setoid (Solutions n M) where
  r f g := ∃ s : Symmetry, s.act f = g
  iseqv := by
    constructor
    · intro f
      refine ⟨(Equiv.refl Axis, false), Subtype.ext (funext fun x => ?_)⟩
      apply congrArg f.val
      exact point_ext fun a => (coord_move (Equiv.refl Axis, false) x a)
    · rintro f _ ⟨s, rfl⟩
      refine ⟨s.inverse, Subtype.ext (funext fun x => ?_)⟩
      exact congrArg f.val (undo s.inverse x)
    · rintro f _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
      refine ⟨(s.1.trans t.1, s.2.xor t.2), Subtype.ext (funext fun x => ?_)⟩
      exact congrArg f.val (compose s t x).symm

private theorem class_act (s : Symmetry) (q : Quotient (congruence n M)) :
    Quotient.mk (congruence n M) (s.act q.out) = q := by
  calc
    _ = Quotient.mk (congruence n M) q.out :=
      (Quotient.sound (s := congruence n M) (a := q.out) (b := s.act q.out) ⟨s, rfl⟩).symm
    _ = q := q.out_eq

/-- Choosing one representative in each class identifies all labelled solutions
with pairs of a symmetry and a class. -/
def orbitEquiv (hn : 2 ≤ n) (M : ℕ) :
    Symmetry × Quotient (congruence n M) ≃ Solutions n M :=
  Equiv.ofBijective (fun p => p.1.act p.2.out) (by
    constructor
    · rintro ⟨s,q⟩ ⟨t,r⟩ h
      change s.act q.out = t.act r.out at h
      have he : q = r := by
        rw [← class_act s q, ← class_act t r, h]
      subst r
      exact Prod.ext (free hn q.out h) rfl
    · intro f
      obtain ⟨s,hs⟩ := Quotient.mk_out (s := congruence n M) f
      exact ⟨(s, Quotient.mk (congruence n M) f), hs⟩)

end Symmetry

/-- Number of labelled solutions up to geometric symmetry. -/
def classCount (n M : ℕ) : ℕ := Fintype.card (Quotient (Symmetry.congruence n M))

theorem symmetry_count (n M : ℕ) (hn : 2 ≤ n) :
    Fintype.card (Solutions n M) = 12 * classCount n M := by
  have h : Fintype.card Symmetry = 12 := by
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_bool, Fintype.card_fin]
    rfl
  rw [← Fintype.card_congr (Symmetry.orbitEquiv hn M), Fintype.card_prod, h]
  rfl

end
end Hex.Count
