import MathProofs.ThreeWiseSharp.Ray27

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf27_0 : GridTree := .leaf none ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf27_0_ok : tree19 sharpRay27 (-1 : ℤ) ![0, 0, 0, 0] ![64, 64, 64, 64] sharpLeaf27_0 := by
  change leaf19 sharpRay27 (-1 : ℤ) ![0, 0, 0, 0] ![64, 64, 64, 64] none ![0, 1, 1, 1, 1, 1]
  decide +kernel

end MathProofs.ConcaveCoverage.Box
