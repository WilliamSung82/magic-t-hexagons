import Hex.Uniform
import Hex.RayProof

/-! A family certificate is checked only once, for all repetition counts. -/
namespace Hex.Rh

theorem from_checks (p : Scheme)
    (localData : localOK p = true)
    (sums : sumsOK p = true)
    (indices : full 4 (p.fs.map Frame.pos) 16 p.c 0 = true)
    (transfer : agree 4 (startTags p.fs p.c) (endTags p.fs p.first) = true)
    (u : full 48 (allRays p.fs Frame.u) 96 (6*p.c) 1 = true)
    (v : full 24 (allRays p.fs Frame.v) 96 (6*p.c) 1 = true)
    (k : ℕ) : TPossible (16*k+p.c) (mainSum (16*k+p.c)) :=
  scheme_sound p k localData sums (full_sound indices k) (agree_sound transfer k)
    (full_sound u k) (full_sound v k)

end Hex.Rh
