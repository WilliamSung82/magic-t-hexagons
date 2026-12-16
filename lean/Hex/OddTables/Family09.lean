import Hex.OddTables.Side09
import Hex.OddCertificate

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

namespace Hex.Rh.OddT

theorem family9 (k : ℕ) : TRoundPossible (16*k+9) :=
  from_checks scheme9 local9
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) k

end Hex.Rh.OddT
