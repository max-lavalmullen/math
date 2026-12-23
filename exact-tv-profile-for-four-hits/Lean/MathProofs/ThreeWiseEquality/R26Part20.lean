import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_155 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_155_ok : tree7 strictRay26 (1 : ℤ) ![0, 32, 0, 0] ![16, 64, 32, 32] isoLeaf26_155 := by
  change leaf7 strictRay26 (1 : ℤ) ![0, 32, 0, 0] ![16, 64, 32, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

end MathProofs.ConcaveCoverage.Box
