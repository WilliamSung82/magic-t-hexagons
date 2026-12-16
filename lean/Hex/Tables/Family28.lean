import Hex.Tables.Side28
import Hex.Certificate

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

namespace Hex.Rh

theorem family28 (k : ℕ) : TPossible (16*k+28) (mainSum (16*k+28)) :=
  from_checks scheme28 local28
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) k

end Hex.Rh
