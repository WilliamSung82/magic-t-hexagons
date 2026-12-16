import Hex.OddTables.Side19
import Hex.OddCertificate

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

namespace Hex.Rh.OddT

theorem family19 (k : ℕ) : TRoundPossible (16*k+19) :=
  from_checks scheme19 local19
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) k

end Hex.Rh.OddT
