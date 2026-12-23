import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_0 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_0_ok : tree7 strictRay26 (1 : ℤ) ![32, 32, 32, 0] ![64, 64, 64, 64] isoLeaf26_0 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 32, 32, 0] ![64, 64, 64, 64] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

end MathProofs.ConcaveCoverage.Box
