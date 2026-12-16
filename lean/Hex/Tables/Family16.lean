import Hex.Tables.Side16
import Hex.Certificate

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

namespace Hex.Rh

theorem family16 (k : ℕ) : TPossible (16*k+16) (mainSum (16*k+16)) :=
  from_checks scheme16 local16
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) k

end Hex.Rh
