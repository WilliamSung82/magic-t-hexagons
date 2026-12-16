import Hex.Check

/-! Magic T-hexagons with the unit triangles labelled from 1 through 6n². -/
namespace Hex

def tIndices (n : ℕ) : List ℕ := List.range (2 * n)

private def tZs (n xy : ℕ) : List ℕ :=
  [3 * n - 2, 3 * n - 1].filterMap fun s =>
    let z := s - xy
    if xy ≤ s ∧ z < 2 * n then some z else none

private theorem tZs_eq (n xy : ℕ) (hn : 0 < n) :
    tZs n xy = (tIndices n).filter fun z =>
      xy + z == 3 * n - 2 || xy + z == 3 * n - 1 := by
  have hl : (tZs n xy).Pairwise (· < ·) := by
    have h : [3 * n - 2, 3 * n - 1].Pairwise (· < ·) := by
      simp
      omega
    apply List.Pairwise.filterMap _ _ h
    intro a a' hlt b hb b' hb'
    simp [ite_eq_iff] at hb hb'
    omega
  have hr := List.Pairwise.filter
    (fun z => xy + z == 3 * n - 2 || xy + z == 3 * n - 1)
    (List.pairwise_lt_range (n := 2 * n))
  apply List.Perm.eq_of_pairwise (fun a b _ _ h₁ h₂ => by omega) hl hr
  apply (List.perm_ext_iff_of_nodup (hl.imp Nat.ne_of_lt) (hr.imp Nat.ne_of_lt)).mpr
  intro z
  simp [tZs, ite_eq_iff]
  omega

/-- Lexicographic order on (x,y,z). For each x and y, the two possible
coordinate sums give the only candidate z values, in increasing order. -/
def tCells (n : ℕ) : List Cell :=
  (tIndices n).flatMap fun x =>
    (tIndices n).flatMap fun y =>
      (tZs n (x + y)).map fun z => (x, y, z)

/-- The two-candidate enumeration agrees, including order, with scanning all triples. -/
theorem tCells_eq (n : ℕ) :
    tCells n = (tIndices n).flatMap fun x =>
      (tIndices n).flatMap fun y =>
        ((tIndices n).filter fun z =>
          x + y + z == 3 * n - 2 || x + y + z == 3 * n - 1).map fun z => (x, y, z) := by
  apply List.flatMap_congr
  intro x hx
  apply List.flatMap_congr
  intro y _
  have hx' := List.mem_range.mp hx
  rw [tZs_eq n (x + y) (by omega)]

def tLabels (n : ℕ) : List ℕ := (List.range (6 * n ^ 2)).map (· + 1)

def TMagic (n M : ℕ) (g : Grid) : Prop :=
  (g.map Prod.fst).Perm (tCells n) ∧
  (g.map Prod.snd).Perm (tLabels n) ∧
  ∀ i ∈ tIndices n, line g X i = M ∧ line g Y i = M ∧ line g Z i = M

def TPossible (n M : ℕ) : Prop := ∃ g : Grid, TMagic n M g

/-- Check the labels in the order of `tCells n`. -/
def tCheck (n M : ℕ) (vs : List ℕ) : Bool :=
  checkGrid (tCells n) (tLabels n) (2 * n) M vs

theorem tWitness (n M : ℕ) (vs : List ℕ) (h : tCheck n M vs = true) : TPossible n M :=
  ⟨(tCells n).zip vs, checkGrid_sound h⟩

end Hex
