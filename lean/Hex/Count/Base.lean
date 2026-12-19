import Hex.Tri
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-! Finite counting model of the raw triangular board and a fixed tiling by lozenges. -/
namespace Hex.Count
open scoped Classical
noncomputable section

abbrev Axis := Fin 3
abbrev Point (n : ℕ) := ↥((tCells n).toFinset)
abbrev Label (n : ℕ) := Fin (6 * n ^ 2)
abbrev Edge (n : ℕ) := Axis × Fin n × Fin n
abbrev Pos (n : ℕ) := Edge n × Bool
abbrev Cut (n : ℕ) := Axis × Fin (2*n+1)

def coord (x : Cell) (a : Axis) : ℕ :=
  if a.val = 0 then X x else if a.val = 1 then Y x else Z x

def loc {n : ℕ} (x : Pos n) : Cell :=
  let a := x.1.1.val
  let p := x.1.2.1.val
  let q := x.1.2.2.val
  let i := n + p - q - 1 + (if x.2 then 1 else 0)
  let j := n-1-p
  let k := n+q
  if a = 0 then (i,j,k) else if a = 1 then (k,i,j) else (j,k,i)

def key {n : ℕ} (e : Edge n) : Cut n :=
  (e.1, ⟨n + e.2.1.val - e.2.2.val, by have := e.2.1.isLt; omega⟩)
abbrev Fiber {n : ℕ} (c : Cut n) := {e : Edge n // key e = c}

def Balanced {n : ℕ} (M : ℕ) (f : Point n → Label n) : Prop :=
  ∀ a : Axis, ∀ i : Fin (2*n),
    (∑ x : Point n, if coord x.val a = i.val then (f x).val + 1 else 0) = M

def BalancedPos {n : ℕ} (M : ℕ) (f : Pos n → Label n) : Prop :=
  ∀ a : Axis, ∀ i : Fin (2*n),
    (∑ x : Pos n, if coord (loc x) a = i.val then (f x).val + 1 else 0) = M

abbrev Solutions (n M : ℕ) :=
  {f : Point n → Label n // Function.Bijective f ∧ Balanced M f}
abbrev SlotSolutions (n M : ℕ) :=
  {f : Pos n → Label n // Function.Bijective f ∧ BalancedPos M f}
abbrev Allocation (n : ℕ) :=
  {u : Pos n → Label n // Function.Bijective u ∧ ∀ e : Edge n, u (e,false) < u (e,true)}

def orient {n : ℕ} (u : Pos n → Label n) (s : Edge n → Bool) (x : Pos n) : Label n :=
  u (x.1, if s x.1 then !x.2 else x.2)

def preSum {n : ℕ} (f : Pos n → Label n) (c : Cut n) : ℕ :=
  ∑ x : Pos n, if coord (loc x) c.1 < c.2.val then (f x).val + 1 else 0

def extendBits {n : ℕ} (c : Cut n) (t : Fiber c → Bool) (e : Edge n) : Bool :=
  if h : key e = c then t ⟨e,h⟩ else false

def LocalOK {n : ℕ} (M : ℕ) (u : Pos n → Label n) (c : Cut n) (t : Fiber c → Bool) : Prop :=
  preSum (orient u (extendBits c t)) c = c.2.val * M

def ways {n : ℕ} (M : ℕ) (u : Pos n → Label n) (c : Cut n) : ℕ :=
  Fintype.card {t : Fiber c → Bool // LocalOK M u c t}

end
end Hex.Count
