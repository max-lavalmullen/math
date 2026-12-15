import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_203 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_203_ok : tree7 strictRay26 (1 : ℤ) ![0, 0, 32, 0] ![16, 32, 64, 32] isoLeaf26_203 := by
  change leaf7 strictRay26 (1 : ℤ) ![0, 0, 32, 0] ![16, 32, 64, 32] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

end MathProofs.ConcaveCoverage.Box
