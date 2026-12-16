import Hex.OddTables.Side07
import Hex.OddCertificate

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

namespace Hex.Rh.OddT

theorem family7 (k : ℕ) : TRoundPossible (16*k+7) :=
  from_checks scheme7 local7
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) k

end Hex.Rh.OddT
