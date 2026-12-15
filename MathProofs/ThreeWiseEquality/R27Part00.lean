import MathProofs.ThreeWiseEquality.Ray27

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf27_0 : GridTree := .leaf none ![0, 1, 1, 1, 1, 1]
theorem isoLeaf27_0_ok : tree7 strictRay27 (-1 : ℤ) ![0, 0, 0, 0] ![64, 64, 64, 64] isoLeaf27_0 := by
  change leaf7 strictRay27 (-1 : ℤ) ![0, 0, 0, 0] ![64, 64, 64, 64] none ![0, 1, 1, 1, 1, 1]
  decide +kernel

end MathProofs.ConcaveCoverage.Box
