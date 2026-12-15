import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_194 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_194_ok : tree19 sharpRay26 (1 : ℤ) ![0, 32, 0, 0] ![16, 64, 32, 32] sharpLeaf26_194 := by
  change leaf19 sharpRay26 (1 : ℤ) ![0, 32, 0, 0] ![16, 64, 32, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

end MathProofs.ConcaveCoverage.Box
