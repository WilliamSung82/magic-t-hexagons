import Hex.Local

/-! The odd case. The target is twice the mean strip sum. We keep the signs
of the two adjacent integers explicit. -/
namespace Hex.Rh.OddT

def goal (n : ℕ) : ℤ := 3 * (n:ℤ) * (6 * (n:ℤ)^2 + 1)
def etaL (h : ℕ) : ℤ := if h % 2 = 0 then 1 else -1
def etaH (h : ℕ) : ℤ := if h = 0 then -1 else etaL h

def Aligned (n : ℕ) (F : Board) : Prop :=
  ∀ i h : ℕ, i < 3 → h < n →
    2 * low n F i h = goal n + etaL h ∧
    2 * high n F i h = goal n + etaH h

def sg (n h : ℕ) : ℤ :=
  if h = 0 then 1 else
  if (h + (4 - n%4)) % 4 = 0 ∨ (h + (4 - n%4)) % 4 = 3 then 1 else -1

def wave (n t s : ℕ) : ℤ :=
  (if min t s % 2 = 0 then 1 else -1) * sg n (t - s + (s - t))

def shade (n b t s : ℕ) : ℤ := (7 + coef b * wave n t s) / 2
def base (n : ℕ) : Board := fun b t s => 6*(n:ℤ)*t + 6*(s:ℤ) + shade n b t s

def adjU (b : ℕ) : ℤ := (1 + coef b) / 2
def adjV (n b : ℕ) : ℤ := (1 + coef b * sg n 1) / 2

def patched (n : ℕ) (U V : Line) : Board := fun b t h =>
  if t = 0 then U b h else if t = 1 then 6*(n:ℤ) + V b h else base n b t h

def correction (n : ℕ) (V : Line) (b h : ℕ) : ℤ :=
  if h < n then V b h - 6*(h:ℤ) - shade n b 1 h else 0

def patchAt (n : ℕ) (U V : Line) (A : ℕ → ℤ) (i h : ℕ) : Prop :=
  let x := Xb (i+1)
  let y := Yb i
  let D := correction n V
  let lhs := 2*(U x h + U y h)
  let rhs := 14*(h:ℤ) + 5*n + 9
  (lhs + 2*(D y h + D x (h+1)) + (if h = 0 then 2*(A (Xb i) + D (Yb (i+1)) 0) else 0)
      = rhs + coef y * sg n h + etaL h) ∧
  (lhs + 2*(D x h + D y (h+1)) + (if h = 0 then 2*(A (Yb (i+1)) + D (Xb i) 0) else 0)
      = rhs + coef x * sg n h + etaH h)
end Hex.Rh.OddT
