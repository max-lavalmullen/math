import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_236 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_236_ok : tree7 strictRay26 (1 : ℤ) ![0, 0, 0, 32] ![16, 32, 32, 64] isoLeaf26_236 := by
  change leaf7 strictRay26 (1 : ℤ) ![0, 0, 0, 32] ![16, 32, 32, 64] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

end MathProofs.ConcaveCoverage.Box
