import Hex.OddTables.Side15
import Hex.OddCertificate

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

namespace Hex.Rh.OddT

theorem family15 (k : ℕ) : TRoundPossible (16*k+15) :=
  from_checks scheme15 local15
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) k

end Hex.Rh.OddT
