import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Cells and line sums on a triangular lattice. A cell is indexed by
the three strips containing it. Coordinates begin at zero. -/
namespace Hex
abbrev Cell := ℕ × ℕ × ℕ
abbrev Grid := List (Cell × ℕ)

def X (c : Cell) := c.1
def Y (c : Cell) := c.2.1
def Z (c : Cell) := c.2.2

def line (g : Grid) (p : Cell → ℕ) (i : ℕ) : ℕ :=
  (g.map fun e => if p e.1 = i then e.2 else 0).sum

end Hex
