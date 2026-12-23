import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_227 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_227_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 40, 16] ![32, 24, 48, 32] sharpLeaf26_227 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 16, 40, 16] ![32, 24, 48, 32] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

end MathProofs.ConcaveCoverage.Box
