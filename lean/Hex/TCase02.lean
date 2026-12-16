import Hex.Tri

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace Hex

private def tValues02 : List ℕ :=
    [14, 8, 20, 11, 22, 17, 7, 3, 2, 10, 23, 13, 9, 21, 5, 15, 18, 1, 6, 24, 4, 12, 19, 16]

theorem tOrder02 : TPossible 2 75 :=
  tWitness 2 75 tValues02 (by decide +kernel)

end Hex
