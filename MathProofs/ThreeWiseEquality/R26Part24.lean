import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_128 : GridTree := .leaf (some (0 : M)) ![1, 1, 0, 1, 1, 1]
theorem isoLeaf26_128_ok : tree7 strictRay26 (1 : ℤ) ![16, 48, 0, 0] ![32, 64, 32, 32] isoLeaf26_128 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 48, 0, 0] ![32, 64, 32, 32] (some (0 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

end MathProofs.ConcaveCoverage.Box
