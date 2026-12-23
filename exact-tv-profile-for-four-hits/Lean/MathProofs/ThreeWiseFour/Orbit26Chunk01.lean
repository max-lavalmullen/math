import MathProofs.ThreeWiseFour.Orbit26Ray

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
theorem leaf26_105 : leafValid ray26 ![16, 0, 0, 0] ![32, 16, 32, 32] (some (5 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
def tree26_1 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem valid26_1 : treeValid ray26 ![16, 0, 0, 0] ![32, 16, 32, 32] tree26_1 := leaf26_105
#print axioms valid26_1
end MathProofs.ConcaveCoverage.Box
