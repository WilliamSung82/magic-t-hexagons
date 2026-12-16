import Hex.Tri

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace Hex

private def tValues04 : List ℕ :=
    [96, 55, 82, 59, 78, 12, 80, 31, 89, 75, 51, 85, 67, 10, 34, 24, 33, 71, 95, 37, 65, 74, 46, 9,
    17, 20, 29, 53, 21, 63, 52, 73, 60, 22, 49, 23, 27, 57, 13, 14, 25, 26, 38, 62, 43, 42, 87,
    54, 84, 88, 68, 15, 8, 1, 5, 16, 45, 6, 50, 35, 86, 19, 56, 64, 92, 48, 61, 18, 90, 40, 7, 44,
    3, 32, 2, 81, 70, 79, 76, 28, 4, 58, 30, 39, 11, 93, 94, 47, 36, 77, 72, 83, 41, 69, 91, 66]

theorem tOrder04 : TPossible 4 582 :=
  tWitness 4 582 tValues04 (by decide +kernel)

end Hex
