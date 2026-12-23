import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_204 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 1, 0, 1]
theorem isoLeaf26_204_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 16, 48] ![32, 32, 32, 64] isoLeaf26_204 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 16, 16, 48] ![32, 32, 32, 64] (some (0 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

end MathProofs.ConcaveCoverage.Box
