import Hex.Tables.Side30
import Hex.Certificate

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

namespace Hex.Rh

theorem family30 (k : ℕ) : TPossible (16*k+30) (mainSum (16*k+30)) :=
  from_checks scheme30 local30
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) k

end Hex.Rh
