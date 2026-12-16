import Hex.Tri
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Six square arrays tile the hexagon in three rhombi. Array 2i is the first
orientation in rhombus i. Array 2i+1 is the transpose of the other orientation. -/
namespace Hex.Rh
open Finset
abbrev Board := ℕ → ℕ → ℕ → ℤ
def Xb (i : ℕ) := 2 * (i % 3)
def Yb (i : ℕ) := 2 * (i % 3) + 1
def R (n : ℕ) (F : Board) (b h : ℕ) := ∑ s ∈ range n, F b h s
def C (n : ℕ) (F : Board) (b h : ℕ) := ∑ t ∈ range n, F b t h
def P (n : ℕ) (F : Board) (b h : ℕ) := ∑ t ∈ range (n-h), F b t (t+h)
def Q (n : ℕ) (F : Board) (b h : ℕ) := ∑ s ∈ range (n-h-1), F b (s+h+1) s
def low (n : ℕ) (F : Board) (i h : ℕ) :=
  R n F (Xb i) h + C n F (Yb i) h + P n F (Xb (i+1)) h + Q n F (Yb (i+1)) h
def high (n : ℕ) (F : Board) (i h : ℕ) :=
  R n F (Yb (i+1)) h + C n F (Xb (i+1)) h + P n F (Yb i) h + Q n F (Xb i) h
def Covers (n : ℕ) (F : Board) : Prop :=
  ∀ v : ℤ, 1 ≤ v → v ≤ 6*(n:ℤ)^2 → ∃ b t s : ℕ, b < 6 ∧ t < n ∧ s < n ∧ F b t s = v
def Aligned (n M : ℕ) (F : Board) : Prop :=
  ∀ i h : ℕ, i < 3 → h < n → low n F i h = (M:ℤ) ∧ high n F i h = (M:ℤ)
end Hex.Rh
