import Hex.OddTables.Side05
import Hex.OddCertificate

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

namespace Hex.Rh.OddT

theorem family5 (k : ℕ) : TRoundPossible (16*k+5) :=
  from_checks scheme5 local5
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) k

end Hex.Rh.OddT
