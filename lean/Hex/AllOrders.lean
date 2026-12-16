import Hex.Tables.Family16
import Hex.Tables.Family20
import Hex.Tables.Family22
import Hex.Tables.Family24
import Hex.Tables.Family26
import Hex.Tables.Family28
import Hex.Tables.Family30
import Hex.Tables.Family34
import Hex.TCase02
import Hex.TCase04
import Hex.TCase06
import Hex.TCase08
import Hex.TCase10
import Hex.TCase12
import Hex.TCase14
import Hex.TCase18
import Hex.TNecessary

/-! The existence theorem and the complete spectrum of possible line sums
for magic hexagons of unit triangles. The order counts triangles along a side. -/
namespace Hex
open Rh

theorem magicT_exists {n : ℕ} (hn : 0 < n) (he : n % 2 = 0) :
    TPossible n (mainSum n) := by
  have cases :
      n = 2 ∨
      n = 4 ∨
      n = 6 ∨
      n = 8 ∨
      n = 10 ∨
      n = 12 ∨
      n = 14 ∨
      n = 18 ∨
      n = 16*((n-16)/16)+16 ∨
      n = 16*((n-20)/16)+20 ∨
      n = 16*((n-22)/16)+22 ∨
      n = 16*((n-24)/16)+24 ∨
      n = 16*((n-26)/16)+26 ∨
      n = 16*((n-28)/16)+28 ∨
      n = 16*((n-30)/16)+30 ∨
      n = 16*((n-34)/16)+34 := by omega
  rcases cases with h2 | h4 | h6 | h8 | h10 | h12 | h14 | h18 | h16 | h20 | h22 | h24 | h26 | h28 | h30 | h34
  · subst n; exact tOrder02
  · subst n; exact tOrder04
  · subst n; exact tOrder06
  · subst n; exact tOrder08
  · subst n; exact tOrder10
  · subst n; exact tOrder12
  · subst n; exact tOrder14
  · subst n; exact tOrder18
  · rw [h16]; exact family16 _
  · rw [h20]; exact family20 _
  · rw [h22]; exact family22 _
  · rw [h24]; exact family24 _
  · rw [h26]; exact family26 _
  · rw [h28]; exact family28 _
  · rw [h30]; exact family30 _
  · rw [h34]; exact family34 _

/-- A magic T-hexagon exists precisely at positive even orders. -/
theorem magicT_iff_even {n : ℕ} (hn : 0 < n) :
    (∃ M : ℕ, ∃ g : Grid, TMagic n M g) ↔ n % 2 = 0 := by
  constructor
  · rintro ⟨M, h⟩
    exact (tNecessary hn (M := M) h).1
  · exact fun he => ⟨mainSum n, magicT_exists hn he⟩

/-- The common sum is forced as well. -/
theorem magicT_spectrum {n M : ℕ} (hn : 0 < n) :
    TPossible n M ↔ n % 2 = 0 ∧ 2*M = 3*n*(6*n^2+1) := by
  refine ⟨tNecessary hn, ?_⟩
  rintro ⟨he, hs⟩
  have hm : M = mainSum n := by unfold mainSum; omega
  rw [hm]
  exact magicT_exists hn he

end Hex
