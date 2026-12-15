import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_38 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_38_ok : tree7 strictRay26 (1 : ℤ) ![48, 0, 0, 0] ![64, 32, 32, 32] isoLeaf26_38 := by
  change leaf7 strictRay26 (1 : ℤ) ![48, 0, 0, 0] ![64, 32, 32, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

end MathProofs.ConcaveCoverage.Box
