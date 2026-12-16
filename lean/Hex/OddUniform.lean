import Hex.OddBridge
import Hex.OddPatch
import Hex.OddLocal
import Hex.FrameRead
import Hex.FrameSum

/-! From an affine certificate to a rounded triangular hexagon at every
parameter. No search or solution for a particular parameter is assumed. -/
namespace Hex.Rh.OddT
open Finset

def sumsOK (p : Scheme) : Bool :=
  arityOK p.fs Frame.u && arityOK p.fs Frame.v &&
  (List.range 6).all fun b =>
    rowOK (rowRays p.fs Frame.u b) p.c (adjU b + p.shift b) &&
    rowOK (rowRays p.fs Frame.v b) p.c (adjV p.c b)

theorem scheme_sound (p : Scheme) (k : ℕ)
    (ok : localOK p = true) (rows : sumsOK p = true)
    (loc : Located p.fs k (16*k+p.c))
    (tags : (emit (startTags p.fs p.c) k).Perm (emit (endTags p.fs p.first) k))
    (us : (emit (plain (allRays p.fs Frame.u)) k).Perm (interval 96 (6*p.c) 1 k))
    (vs : (emit (plain (allRays p.fs Frame.v)) k).Perm (interval 96 (6*p.c) 1 k)) :
    TRoundPossible (16*k+p.c) := by
  have hc := (local_fields ok).1
  have hn : 5 ≤ 16*k+p.c := by omega
  have he : (16*k+p.c)%2=1 := by omega
  simp only [sumsOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at rows
  obtain ⟨⟨arU,arV⟩,tot⟩ := rows
  unfold interval at us vs
  rw [show 96*k+6*p.c = 6*(16*k+p.c) by omega] at us vs
  obtain ⟨U,rU,cU,sumU⟩ := line_exists loc Frame.u arU us
  obtain ⟨V,rV,cV,sumV⟩ := line_exists loc Frame.v arV vs
  apply realize he (patched (16*k+p.c) U V) (patched_covers (by omega) U V cU cV)
  apply patched_aligned hn he U V p.shift
  · intro b hb
    rw [sumU b hb, rowOK_all (tot b hb).1]
  · intro b hb
    rw [sumV b hb, rowOK_all (tot b hb).2]
    have hmod : (16*k+p.c) % 4 = p.c % 4 := by omega
    simp only [adjV, sg, hmod]
  intro i h hi hh
  obtain ⟨f,hf,r,hr,rfl⟩ := find_here loc h hh
  refine pair_val ok rU hf hr ?_ ?_ ?_ i hi
  · intro b hb
    obtain ⟨g,hg,v,hv,eq,et⟩ := follow_zero (by omega) tags
    rw [← et, ← eq]
    exact here_val ok rV hg hv (frame_lt loc hg hv) b hb
  · exact here_val ok rV hf hr hh
  · intro b hb
    rcases follow_next tags hf hr with ⟨eq,et⟩ | ⟨g,hg,v,hv,eq,et⟩
    · rw [eq,et,(local_fields ok).2.1 b hb]
      simp [correction]
    · rw [← eq, ← et]
      exact here_val ok rV hg hv (frame_lt loc hg hv) b hb

end Hex.Rh.OddT
