import Hex.Short
import Hex.OddOrders

/-! Simultaneously nearest sums on each strip and all prefixes of strips.
All errors are doubled, to work over the integers only. -/
namespace Hex
open Finset

def direction (p : Cell → ℕ) : Prop := p = X ∨ p = Y ∨ p = Z

def filling (n : ℕ) (g : Grid) : Prop :=
  (g.map Prod.fst).Perm (tCells n) ∧ (g.map Prod.snd).Perm (tLabels n)

def tError (n j : ℕ) : ℤ := if n%2=0 then 0 else tSign n j

/-- The numerator of the common mean, expressed over the denominator two. -/
def tTotal (n : ℕ) : ℤ := 3*(n:ℤ)*(6*(n:ℤ)^2+1)

def profile (n : ℕ) (g : Grid) : Prop :=
  ∀ p : Cell → ℕ, direction p → ∀ j < 2*n,
    2 * (line g p j : ℤ) = tTotal n + tError n j

/-- A single filling with exactly prescribed strip totals on all three axes. -/
theorem magicT_profile {n : ℕ} (hn : 0 < n) :
    ∃ g : Grid, filling n g ∧ profile n g := by
  by_cases he : n%2 = 0
  · have h := magicT_short_exists hn he
    have eq := ((magicT_short hn).mp h).2
    obtain ⟨g,hc,hl,hr⟩ := h
    have eq' : 2 * (↑(3*n*(6*n^2+1)/2 : ℕ) : ℤ) = tTotal n := by
      unfold tTotal
      exact_mod_cast eq
    refine ⟨g,⟨hc,hl⟩,?_⟩
    intro p hp j hj
    obtain ⟨hx,hy,hz⟩ := hr j (List.mem_range.mpr hj)
    rcases hp with rfl | rfl | rfl <;> simp only [hx,hy,hz,tError,he,ite_true,add_zero,eq']
  · obtain ⟨g,hc,hl,hr⟩ := magicT_odd (n := n) (by omega)
    refine ⟨g,⟨hc,hl⟩,?_⟩
    intro p hp j hj
    obtain ⟨hx,hy,hz⟩ := hr j (List.mem_range.mpr hj)
    simp only [tError,he,ite_false]
    rcases hp with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz

theorem tError_pair (n a : ℕ) :
    tError n (2*a) + tError n (2*a+1) = 0 := by
  unfold tError tSign
  split_ifs <;> omega

theorem tError_size (n j : ℕ) :
    |tError n j| = ((n % 2 : ℕ) : ℤ) := by
  unfold tError tSign
  split_ifs <;> simp [abs_of_nonneg (by decide : (0:ℤ) ≤ 1)] <;> omega

def stripPrefix (g : Grid) (p : Cell → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ range k, line g p j

/-- Taking two consecutive strips starting at an even index is exact. -/
theorem profile_pairs {n : ℕ} {g : Grid} (hp : profile n g)
    (p : Cell → ℕ) (hd : direction p) (a : ℕ) (ha : a < n) :
    (line g p (2*a) : ℤ) + line g p (2*a+1) = tTotal n := by
  have h0 := hp p hd (2*a) (by omega)
  have h1 := hp p hd (2*a+1) (by omega)
  have h2 := tError_pair n a
  omega

private theorem prefix_even {n : ℕ} {g : Grid} (hp : profile n g)
    (p : Cell → ℕ) (hd : direction p) (a : ℕ) (ha : a ≤ n) :
    (stripPrefix g p (2*a) : ℤ) = (a:ℤ) * tTotal n := by
  induction a with
  | zero => simp [stripPrefix]
  | succ a ih =>
    have h := profile_pairs hp p hd a (by omega)
    have h' := ih (by omega)
    unfold stripPrefix at *
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ]
    push_cast
    rw [add_assoc,h,h']
    ring

theorem profile_prefix {n : ℕ} {g : Grid} (hp : profile n g)
    (p : Cell → ℕ) (hd : direction p) (k : ℕ) (hk : k ≤ 2*n) :
    |2*(stripPrefix g p k : ℤ) - (k:ℤ)*tTotal n| =
      (((k%2)*(n%2) : ℕ) : ℤ) := by
  let a := k/2
  have he := prefix_even hp p hd a (by unfold a; omega)
  rcases show k = 2*a ∨ k = 2*a+1 by unfold a; omega with h|h
  · rw [h,he,show 2*a%2=0 by omega,zero_mul,Nat.cast_zero]
    push_cast
    rw [show 2*((a:ℤ)*tTotal n) - 2*a*tTotal n = 0 by ring,abs_zero]
  · have hl := hp p hd (2*a) (by omega)
    rw [h,show (2*a+1)%2=1 by omega,one_mul]
    unfold stripPrefix at he ⊢
    rw [sum_range_succ]
    push_cast
    rw [he]
    convert tError_size n (2*a) using 2
    · linarith only [hl]
    · omega

/-- For k=1 this is the parity obstruction for each line individually.
The same obstruction is sharp for all prefix lengths simultaneously. -/
theorem rounded_lower_bound (n k v : ℕ) :
    (((k%2)*(n%2) : ℕ) : ℤ) ≤ |2*(v:ℤ) - (k:ℤ)*tTotal n| := by
  by_cases hz : k%2 = 0 ∨ n%2 = 0
  · rcases hz with h|h <;> simp [h, abs_nonneg]
  have hk : k%2=1 := by omega
  have hn : n%2=1 := by omega
  have hm : ((k:ℤ)*tTotal n)%2=1 := by
    unfold tTotal
    have ha : (k:ℤ)%2=1 := by omega
    have hb : (n:ℤ)%2=1 := by omega
    have hc : (6*(n:ℤ)^2+1)%2=1 := by omega
    rw [Int.mul_emod,ha,Int.mul_emod (3*(n:ℤ)),hc,Int.mul_emod 3,hb]
    decide
  rw [hk,hn]
  have h : 2*(v:ℤ) - (k:ℤ)*tTotal n ≠ 0 := by omega
  rcases lt_or_gt_of_ne h with h|h
  · rw [abs_of_neg h]
    omega
  · rw [abs_of_pos h]
    omega

/-- Every strip and every prefix of strips, in each direction, attains its
smallest conceivable absolute error among integer totals. -/
theorem magicT_optimal {n : ℕ} (hn : 0 < n) :
    ∃ g : Grid, filling n g ∧
    ∀ p : Cell → ℕ, direction p →
      (∀ j < 2*n, |2*(line g p j : ℤ) - tTotal n| = ((n%2 : ℕ) : ℤ)) ∧
      (∀ k ≤ 2*n, |2*(stripPrefix g p k : ℤ) - (k:ℤ)*tTotal n| =
        (((k%2)*(n%2) : ℕ) : ℤ)) := by
  obtain ⟨g,hf,hp⟩ := magicT_profile hn
  refine ⟨g,hf,fun p hd => ⟨?_,profile_prefix hp p hd⟩⟩
  intro j hj
  rw [hp p hd j hj,add_sub_cancel_left,tError_size]

end Hex
