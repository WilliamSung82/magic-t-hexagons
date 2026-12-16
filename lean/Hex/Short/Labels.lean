import Hex.Short.Core

/-! Parity of the centered digits and coverage of the consecutive label blocks. -/
namespace Hex.Rh.Short

private theorem odd_vectors (b : ℕ) (hb : b < 6) :
    N b % 2 = 1 ∧ D b % 2 = 1 ∧ E b % 2 = 1 ∧
    L 0 b % 2 = 1 ∧ L 1 b % 2 = 1 ∧ six 11 5 7 3 9 1 b % 2 = 1 :=
  (by decide +kernel : ∀ x ∈ List.range 6, N x % 2 = 1 ∧ D x % 2 = 1 ∧ E x % 2 = 1 ∧
    L 0 x % 2 = 1 ∧ L 1 x % 2 = 1 ∧ six 11 5 7 3 9 1 x % 2 = 1)
    b (List.mem_range.mpr hb)

private theorem odd_exchange (m j b : ℕ) (hb : b < 6) :
    Pv (kind m j) b % 2 = 1 ∧ Qv (kind m j) b % 2 = 1 ∧
    Fv (kind m j) b % 2 = 1 ∧ Gv (kind m j) b % 2 = 1 ∧ K (kind m j) b % 2 = 1 := by
  have h : kind m j < 3 := by unfold kind; split <;> omega
  exact (by decide +kernel : ∀ k ∈ List.range 3, ∀ x ∈ List.range 6,
    Pv k x % 2 = 1 ∧ Qv k x % 2 = 1 ∧ Fv k x % 2 = 1 ∧ Gv k x % 2 = 1 ∧ K k x % 2 = 1)
    _ (List.mem_range.mpr h) b (List.mem_range.mpr hb)

private theorem kodd {j : ℕ} {z : ℤ} (h : z%2 = 1) : shift j z % 2 = 1 := by
  unfold shift
  split_ifs <;> omega

private theorem right_odd (m b t r : ℕ) (hb : b < 6) : right m b t r % 2 = 1 := by
  obtain ⟨n,d,e,l0,l1,_⟩ := odd_vectors b hb
  obtain ⟨n',d',e',_⟩ := odd_vectors (bar b) (bar_lt hb)
  have oddU (j : ℕ) : U m b j r % 2 = 1 := by
    obtain ⟨p,_,f,_⟩ := odd_exchange m j b hb
    unfold U
    split
    · exact kodd f
    split
    · exact kodd p
    split_ifs <;> omega
  have oddV (j : ℕ) : V m b j r % 2 = 1 := by
    obtain ⟨_,q,_,g,_⟩ := odd_exchange m j b hb
    unfold V
    split
    · exact kodd g
    split
    · exact kodd q
    split_ifs <;> omega
  unfold right
  split
  · unfold mid
    split
    · unfold L
      split
      · exact l0
      · exact l1
    obtain ⟨_,_,_,_,k⟩ := odd_exchange m r b hb
    omega
  split
  · exact oddU _
  · exact oddV _

theorem twice (m : ℕ) : TwiceRule m := by
  intro b t s hb _ _
  have ho : a m b t s % 2 = 1 := by
    have h := (odd_vectors b hb).2.2.2.2.2
    have hl := right_odd m (bar b) (2*m-t) (m-1-s) (bar_lt hb)
    have hr := right_odd m b t (s-m) hb
    unfold a top
    split_ifs <;> omega
  have hp : 2*((12*(m:ℤ)+1+a m b t s)/2) = 12*(m:ℤ)+1+a m b t s := by omega
  unfold board
  linarith only [hp]

theorem covers {m : ℕ} (hm : 2 ≤ m) (hd : DigitRule m) : Covers (2*m) (board m) := by
  intro v lo hi
  let t := (v-1)/(12*(m:ℤ))
  let k := (v-1)%(12*(m:ℤ))
  have pos : 0 < 12*(m:ℤ) := by omega
  have ht : 0 ≤ t := (Int.le_ediv_iff_mul_le pos).mpr (by omega)
  have ht' : t < 2*(m:ℤ) := Int.ediv_lt_of_lt_mul pos (by push_cast at hi; linarith)
  have hk : 0 ≤ k := Int.emod_nonneg _ (ne_of_gt pos)
  have hk' : k < 12*(m:ℤ) := Int.emod_lt_of_pos _ pos
  have eq : 12*(m:ℤ)*t+k = v-1 := Int.mul_ediv_add_emod _ _
  obtain ⟨b,s,hb,hs,hs'⟩ := hd t.toNat (by omega) (2*k+1-12*(m:ℤ))
    (by omega) (by omega) (by omega)
  refine ⟨b,t.toNat,s,hb,by omega,hs,?_⟩
  have h := twice m b t.toNat s hb (by omega) hs
  rw [hs',Int.toNat_of_nonneg ht] at h
  linarith only [eq,h]

end Hex.Rh.Short
