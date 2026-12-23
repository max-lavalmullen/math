import MathProofs.ThreeWiseFour.Orbit26Ray

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
theorem leaf26_106 : leafValid ray26 ![0, 0, 0, 0] ![16, 32, 32, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
def tree26_0 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem valid26_0 : treeValid ray26 ![0, 0, 0, 0] ![16, 32, 32, 32] tree26_0 := leaf26_106
#print axioms valid26_0
end MathProofs.ConcaveCoverage.Box
