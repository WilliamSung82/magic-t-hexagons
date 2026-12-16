import Hex.Tables.Side34
import Hex.Certificate

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

namespace Hex.Rh

theorem family34 (k : ℕ) : TPossible (16*k+34) (mainSum (16*k+34)) :=
  from_checks scheme34 local34
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) k

end Hex.Rh
