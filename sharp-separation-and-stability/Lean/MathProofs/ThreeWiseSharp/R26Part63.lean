import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_0 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_0_ok : tree19 sharpRay26 (1 : ℤ) ![32, 32, 32, 0] ![64, 64, 64, 64] sharpLeaf26_0 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 32, 32, 0] ![64, 64, 64, 64] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

end MathProofs.ConcaveCoverage.Box
