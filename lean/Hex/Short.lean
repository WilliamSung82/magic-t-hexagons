import Hex.Short.Rows
import Hex.Short.Columns
import Hex.Short.Digits
import Hex.Short.Labels
import Hex.Short.Algebra
import Hex.RhBridge
import Hex.TCase02
import Hex.TNecessary

/-! This proof of the all-even result stands on its own. No family certificates
or large exceptional boards are imported. -/
namespace Hex
namespace Rh.Short

theorem construction {m : ℕ} (hm : 2 ≤ m) :
    TMagic (2*m) (3*(2*m)*(6*(2*m)^2+1)/2) (Bridge.grid (2*m) (board m)) := by
  have hcov := covers hm (digits hm)
  have ha := aligned hm (twice m) (rows hm) (columns hm)
  refine ⟨?_,?_,?_⟩
  · simpa only [Bridge.grid,List.map_map,Function.comp_def] using Bridge.cells_perm (2*m)
  · simpa only [Bridge.grid,List.map_map,Function.comp_def] using Bridge.labels_perm hcov
  · intro j hj
    have hn : 0 < 2*m := by omega
    have h := List.mem_range.mp hj
    obtain ⟨hx,hy,hz⟩ := Bridge.grid_lines hcov j
    exact ⟨Int.ofNat_inj.mp (hx.trans (Bridge.around_eq hn ha (by decide) h)),
      Int.ofNat_inj.mp (hy.trans (Bridge.around_eq hn ha (by decide) h)),
      Int.ofNat_inj.mp (hz.trans (Bridge.around_eq hn ha (by decide) h))⟩

end Rh.Short

/-- The direct formula proves sufficiency, with only the side-2 figure separate. -/
theorem magicT_short_exists {n : ℕ} (hn : 0 < n) (he : n%2=0) :
    TPossible n (3*n*(6*n^2+1)/2) := by
  by_cases h : n=2
  · subst n
    exact tOrder02
  have hm : 2 ≤ n/2 := by omega
  have e : n = 2*(n/2) := by omega
  rw [e]
  exact ⟨_, Rh.Short.construction hm⟩

theorem magicT_short {n M : ℕ} (hn : 0 < n) :
    TPossible n M ↔ n%2=0 ∧ 2*M=3*n*(6*n^2+1) := by
  refine ⟨tNecessary hn,?_⟩
  rintro ⟨he,hM⟩
  have h : M = 3*n*(6*n^2+1)/2 := by omega
  rw [h]
  exact magicT_short_exists hn he

theorem magicT_short_iff {n : ℕ} (hn : 0 < n) :
    (∃ M g, TMagic n M g) ↔ n%2=0 := by
  constructor
  · rintro ⟨M,h⟩
    exact (tNecessary hn (M := M) h).1
  · exact fun he => ⟨_,magicT_short_exists hn he⟩

end Hex
