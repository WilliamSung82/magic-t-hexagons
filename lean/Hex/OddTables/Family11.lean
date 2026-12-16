import Hex.OddTables.Side11
import Hex.OddCertificate

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

namespace Hex.Rh.OddT

theorem family11 (k : ℕ) : TRoundPossible (16*k+11) :=
  from_checks scheme11 local11
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) k

end Hex.Rh.OddT
