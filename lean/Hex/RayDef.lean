import Hex.RhDef
namespace Hex.Rh

/-- A single point if d = 0, otherwise k consecutive terms with step d. -/
structure Ray where
  a : ℕ
  b : ℕ
  d : ℕ
  deriving DecidableEq, Repr

def Ray.len (v : Ray) (k : ℕ) : ℕ := if v.d = 0 then 1 else k
def Ray.atVal (v : Ray) (k r : ℕ) := v.a*k+v.b+v.d*r
def Ray.values (v : Ray) (k : ℕ) := (List.range (v.len k)).map (v.atVal k)
abbrev TagRay := ℕ × Ray
def emit (xs : List TagRay) (k : ℕ) : List (ℕ × ℕ) :=
  xs.flatMap fun x => (x.2.values k).map fun v => (x.1,v)
def plain (xs : List Ray) := xs.map fun v => (0,v)
def interval (a b offset : ℕ) (k : ℕ) : List (ℕ × ℕ) :=
  (List.range (a*k+b)).map (fun i => (0,i+offset))
end Hex.Rh
