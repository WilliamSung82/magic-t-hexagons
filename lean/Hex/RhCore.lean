import Hex.RhDef

namespace Hex.Rh
def coef (b : ℕ) : ℤ := match b with
  | 0 => -5
  | 1 => 5
  | 2 => 3
  | 3 => -3
  | 4 => 1
  | _ => -1

def sg (n h : ℕ) : ℤ :=
  let c : ℤ := if h % 4 = 0 ∨ h % 4 = 3 then 1 else -1
  if n % 4 = 2 ∧ h + 2 < n then -c else c

def wave (n t s : ℕ) : ℤ :=
  (if min t s % 2 = 0 then 1 else -1) * sg n (t - s + (s - t))

def shade (n b t s : ℕ) : ℤ := (7 + coef b * wave n t s) / 2

def base (n : ℕ) : Board := fun b t s => 6*(n:ℤ)*t + 6*(s:ℤ) + shade n b t s

def rowTarget (n : ℕ) : ℤ := 3*(n:ℤ)^2 + (n:ℤ)/2

def mainSum (n : ℕ) := 3*n*(6*n^2+1)/2

def patched (n : ℕ) (U V : ℕ → ℕ → ℤ) : Board := fun b t h =>
  if t = 0 then U b h else if t = 1 then 6*(n:ℤ) + V b h else base n b t h

def correction (n : ℕ) (V : ℕ → ℕ → ℤ) (b h : ℕ) : ℤ :=
  if h < n then V b h - 6*(h:ℤ) - shade n b 1 h else 0

def patchAt (n : ℕ) (U V : ℕ → ℕ → ℤ) (A : ℕ → ℤ) (i h : ℕ) : Prop :=
  let x := Xb (i+1)
  let y := Yb i
  let D := correction n V
  let lhs := 2*(U x h + U y h)
  let rhs := 14*(h:ℤ) + 5*n + 9
  (lhs + 2*(D y h + D x (h+1)) + (if h = 0 then 2*(A (Xb i) + D (Yb (i+1)) 0) else 0)
      = rhs + coef y * sg n h) ∧
  (lhs + 2*(D x h + D y (h+1)) + (if h = 0 then 2*(A (Yb (i+1)) + D (Xb i) 0) else 0)
      = rhs + coef x * sg n h)

end Hex.Rh
