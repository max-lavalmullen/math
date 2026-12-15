import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_38 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_38_ok : tree19 sharpRay26 (1 : ℤ) ![48, 0, 0, 0] ![64, 32, 32, 32] sharpLeaf26_38 := by
  change leaf19 sharpRay26 (1 : ℤ) ![48, 0, 0, 0] ![64, 32, 32, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

end MathProofs.ConcaveCoverage.Box
