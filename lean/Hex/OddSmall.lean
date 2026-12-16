import Hex.OddBridge

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Hex.Rh.OddT

private def smallLabels1 : List ℕ := [4, 2, 5, 6, 1, 3]

theorem rounded1 : TRoundPossible 1 := by
  refine ⟨(tCells 1).zip smallLabels1, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · unfold tIndices
    decide +kernel

private def smallLabels3 : List ℕ := [17, 37, 12, 43, 36, 49, 54, 34, 6, 38, 22, 15, 32, 21, 31, 48, 53, 29, 44, 9, 23, 1, 2, 10, 19, 16, 42, 47, 50, 24, 28, 7, 4, 25, 3, 40, 11, 8, 41, 26, 5, 14, 20, 27, 46, 33, 35, 18, 13, 30, 39, 52, 45, 51]

theorem rounded3 : TRoundPossible 3 := by
  refine ⟨(tCells 3).zip smallLabels3, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · unfold tIndices
    decide +kernel

end Hex.Rh.OddT
