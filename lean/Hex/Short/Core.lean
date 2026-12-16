import Hex.RhDef

/-! A direct construction using reflected row pairs and three fixed
six-entry exchanges, valid for all even sides 2m with m at least two. -/
namespace Hex.Rh.Short
open Finset

def bar (b : ℕ) := if b % 2 = 0 then b + 1 else b - 1

theorem bar_lt {b : ℕ} (hb : b < 6) : bar b < 6 := by
  unfold bar
  split <;> omega

@[simp] theorem bar_bar (b : ℕ) : bar (bar b) = b := by
  unfold bar
  split_ifs <;> omega

@[simp] theorem bar_Xb (i : ℕ) : bar (Xb i) = Yb i := by
  unfold bar Xb Yb
  split <;> omega

@[simp] theorem bar_Yb (i : ℕ) : bar (Yb i) = Xb i := by
  unfold bar Xb Yb
  split <;> omega

def six (a b c d e f : ℤ) : ℕ → ℤ
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

def kind (m j : ℕ) : ℕ :=
  if j=1 ∧ m%2=1 then 2 else (m-j)%2

def shift (j : ℕ) (z : ℤ) :=
  if z > 11 then z+12*((j:ℤ)-1) else if z < -11 then z-12*((j:ℤ)-1) else z

def N : ℕ → ℤ := six 1 11 3 9 5 7
def D : ℕ → ℤ := six 1 7 3 11 5 9
def E : ℕ → ℤ := six 1 7 11 3 9 5

def L (m : ℕ) : ℕ → ℤ :=
  if m%2=0 then six (-11) (-1) 9 7 (-5) (-3)
  else six (-3) 1 (-5) (-9) (-11) (-7)

def Pv : ℕ → ℕ → ℤ
  | 0 => six 13 (-1) 17 5 23 (-3)
  | 1 => six 15 13 19 5 (-3) 21
  | _ => six 5 15 3 9 19 13

def Qv : ℕ → ℕ → ℤ
  | 0 => six 13 17 5 19 (-3) 21
  | 1 => six 1 13 5 17 21 (-1)
  | _ => six 17 1 23 15 (-1) 7

def Fv : ℕ → ℕ → ℤ
  | 0 => six 7 1 9 11 21 (-15)
  | 1 => six 9 3 (-19) 23 11 7
  | _ => six (-21) 21 17 23 7 (-3)

def Gv : ℕ → ℕ → ℤ
  | 0 => six (-19) 9 11 7 (-15) 23
  | 1 => six 15 11 23 (-17) 7 9
  | _ => six 13 (-11) 9 5 11 19

def K : ℕ → ℕ → ℤ
  | 0 => six 1 11 5 3 7 9
  | 1 => six 11 1 3 5 9 7
  | _ => six 5 11 1 3 9 7


def U (m b j r : ℕ) : ℤ :=
  if r=0 then shift j (Fv (kind m j) b)
  else if r=j then shift j (Pv (kind m j) b)
  else if r<j then 12*(r:ℤ)+N b
  else if (m-r)%2=0 then 12*(r:ℤ)+D b
  else 12*(r:ℤ)+E (bar b)

def V (m b j r : ℕ) : ℤ :=
  if r=0 then shift j (Gv (kind m j) b)
  else if r=j then shift j (Qv (kind m j) b)
  else if r<j then 12*(r:ℤ)+N (bar b)
  else if (m-r)%2=0 then 12*(r:ℤ)+E b
  else 12*(r:ℤ)+D (bar b)

def mid (m b r : ℕ) : ℤ :=
  if r=0 then L m b else 12*(r:ℤ)+K (kind m r) b

def right (m b t r : ℕ) : ℤ :=
  if t=m then mid m b r else if t<m then U m b t r else V m b (2*m-t) r

def top (b r : ℕ) : ℤ := 12*(r:ℤ) + six 11 5 7 3 9 1 b

def a (m : ℕ) : Board := fun b t s =>
  if t=0 then
    if s<m then -top b (m-1-s) else top b (s-m)
  else
    if s<m then -right m (bar b) (2*m-t) (m-1-s) else right m b t (s-m)

def board (m : ℕ) : Board := fun b t s =>
  12*(m:ℤ)*t + (12*(m:ℤ)+1+a m b t s)/2

def delta (m h : ℕ) : ℤ := 2*(h:ℤ)+1-2*(m:ℤ)

def RowRule (m : ℕ) : Prop :=
  ∀ b t : ℕ, b < 6 → t < 2*m → R (2*m) (a m) b t = 0

def ColRule (m : ℕ) : Prop :=
  ∀ b h : ℕ, b < 6 → h < 2*m →
    C (2*m) (a m) b h = a m b 0 h + (12*(m:ℤ)-11)*delta m h

def DigitRule (m : ℕ) : Prop :=
  ∀ t : ℕ, t < 2*m → ∀ z : ℤ, -(12*(m:ℤ)) < z → z < 12*(m:ℤ) → z%2=1 →
    ∃ b s : ℕ, b < 6 ∧ s < 2*m ∧ a m b t s = z

def TwiceRule (m : ℕ) : Prop :=
  ∀ b t s : ℕ, b < 6 → t < 2*m → s < 2*m →
    2 * board m b t s = 24*(m:ℤ)*t + (12*(m:ℤ)+1) + a m b t s

theorem a_opp {m b t s : ℕ} (ht : 0 < t) (ht' : t < 2*m) (hs : s < 2*m) :
    a m b t s = -a m (bar b) (2*m-t) (2*m-1-s) := by
  have h : 2*m-(2*m-t) = t := by omega
  unfold a
  rw [h,bar_bar]
  rw [ite_eq_right (by omega : t ≠ 0), ite_eq_right (by omega : 2*m-t ≠ 0)]
  by_cases h0 : s < m
  · rw [ite_eq_left h0, ite_eq_right (by omega : ¬ 2*m-1-s < m), show 2*m-1-s-m=m-1-s by omega]
  · rw [ite_eq_right h0, ite_eq_left (by omega : 2*m-1-s < m),neg_neg,
      show m-1-(2*m-1-s)=s-m by omega]

theorem top_pair (m i h : ℕ) (hi : i < 3) :
    a m (Xb (i+1)) 0 h + a m (Yb i) 0 h = 12 * delta m h := by
  rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl <;>
    norm_num [a,top,Xb,Yb,six,delta] <;> split_ifs <;> omega

end Hex.Rh.Short
