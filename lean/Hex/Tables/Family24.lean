import Hex.Tables.Side24
import Hex.Certificate

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

namespace Hex.Rh

theorem family24 (k : ℕ) : TPossible (16*k+24) (mainSum (16*k+24)) :=
  from_checks scheme24 local24
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) k

end Hex.Rh
