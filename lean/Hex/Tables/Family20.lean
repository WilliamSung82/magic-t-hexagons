import Hex.Tables.Side20
import Hex.Certificate

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

namespace Hex.Rh

theorem family20 (k : ℕ) : TPossible (16*k+20) (mainSum (16*k+20)) :=
  from_checks scheme20 local20
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) k

end Hex.Rh
