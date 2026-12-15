import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_147 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_147_ok : tree19 sharpRay26 (1 : ℤ) ![24, 40, 16, 16] ![32, 48, 32, 32] sharpLeaf26_147 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 40, 16, 16] ![32, 48, 32, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

end MathProofs.ConcaveCoverage.Box
