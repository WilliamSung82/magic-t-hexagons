import Hex.OddTables.Side13
import Hex.OddCertificate

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

namespace Hex.Rh.OddT

theorem family13 (k : ℕ) : TRoundPossible (16*k+13) :=
  from_checks scheme13 local13
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) k

end Hex.Rh.OddT
