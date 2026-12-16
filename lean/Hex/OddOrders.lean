import Hex.OddSmall
import Hex.OddTables.Family05
import Hex.OddTables.Family07
import Hex.OddTables.Family09
import Hex.OddTables.Family11
import Hex.OddTables.Family13
import Hex.OddTables.Family15
import Hex.OddTables.Family17
import Hex.OddTables.Family19

/-! An optimal and direction-independent choice of rounding at all odd orders. -/
namespace Hex
open Rh.OddT

theorem magicT_odd {n : ℕ} (ho : n%2=1) : TRoundPossible n := by
  have cases :
      n = 1 ∨ n = 3 ∨
      n = 16*((n-5)/16)+5 ∨
      n = 16*((n-7)/16)+7 ∨
      n = 16*((n-9)/16)+9 ∨
      n = 16*((n-11)/16)+11 ∨
      n = 16*((n-13)/16)+13 ∨
      n = 16*((n-15)/16)+15 ∨
      n = 16*((n-17)/16)+17 ∨
      n = 16*((n-19)/16)+19 := by omega
  rcases cases with h1 | h3 | h5 | h7 | h9 | h11 | h13 | h15 | h17 | h19
  · subst n; exact rounded1
  · subst n; exact rounded3
  · rw [h5]; exact family5 _
  · rw [h7]; exact family7 _
  · rw [h9]; exact family9 _
  · rw [h11]; exact family11 _
  · rw [h13]; exact family13 _
  · rw [h15]; exact family15 _
  · rw [h17]; exact family17 _
  · rw [h19]; exact family19 _

end Hex
