import Hex.RayDef
import Hex.RhCore

namespace Hex.Rh
open Finset

/-- The local data of one column, or of a run of parallel columns. The two
identifiers index vectors of six corrections to the second row. -/
structure Frame where
  pos : Ray
  u : ℕ → Ray
  v : ℕ → Ray
  here : ℕ
  next : ℕ

abbrev Family := List Frame
abbrev Line := ℕ → ℕ → ℤ
abbrev Select := Frame → ℕ → Ray

def arityOK (fs : Family) (sel : Select) : Bool :=
  fs.all fun f => (List.range 6).all fun b => decide ((sel f b).d = 0 ↔ f.pos.d = 0)

def rowRays (fs : Family) (sel : Select) (b : ℕ) := fs.map (fun f => sel f b)

def allRays (fs : Family) (sel : Select) :=
  (List.range 6).flatMap (fun b => rowRays fs sel b)

def startTags (fs : Family) (c : ℕ) : List TagRay :=
  (fs.map fun f => (f.here, f.pos)) ++ [(0,⟨16,c,0⟩)]

def endTags (fs : Family) (initID : ℕ) : List TagRay :=
  (initID,⟨0,0,0⟩) :: (fs.map fun f => (f.next, {f.pos with b := f.pos.b+1}))

def Located (fs : Family) (k n : ℕ) : Prop :=
  (emit (plain (fs.map Frame.pos)) k).Perm ((List.range n).map (fun i => (0,i)))

def Runs (fs : Family) (sel : Select) (k : ℕ) (U : Line) : Prop :=
  ∀ f ∈ fs, ∀ r < f.pos.len k, ∀ b < 6,
    U b (f.pos.atVal k r) = ((sel f b).atVal k r : ℤ)

def summed (xs : List Ray) (k : ℕ) : ℤ :=
  (((xs.flatMap (fun v => v.values k)).map (fun x => (x:ℤ))).sum)

def supplies (n : ℕ) (U : Line) : Prop :=
  ∀ v : ℕ, 1 ≤ v → v ≤ 6*n → ∃ b h : ℕ, b < 6 ∧ h < n ∧ U b h = (v:ℤ)

def enumTags (fs : Family) (k : ℕ) : List (ℕ × ℕ) :=
  emit (fs.map fun f => (f.here, f.pos)) k
end Hex.Rh
