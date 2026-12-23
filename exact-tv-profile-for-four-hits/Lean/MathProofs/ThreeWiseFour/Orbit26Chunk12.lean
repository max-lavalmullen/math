import MathProofs.ThreeWiseFour.Orbit26Ray

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
theorem leaf26_13 : leafValid ray26 ![48, 0, 0, 0] ![64, 32, 32, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
def tree26_12 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem valid26_12 : treeValid ray26 ![48, 0, 0, 0] ![64, 32, 32, 32] tree26_12 := leaf26_13
#print axioms valid26_12
end MathProofs.ConcaveCoverage.Box
