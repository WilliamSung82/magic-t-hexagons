import Hex.Tables.Side26
import Hex.Certificate

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

namespace Hex.Rh

theorem family26 (k : ℕ) : TPossible (16*k+26) (mainSum (16*k+26)) :=
  from_checks scheme26 local26
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) k

end Hex.Rh
