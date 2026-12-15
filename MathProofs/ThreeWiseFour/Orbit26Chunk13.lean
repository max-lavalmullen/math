import MathProofs.ThreeWiseFour.Orbit26Ray

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
theorem leaf26_12 : leafValid ray26 ![32, 0, 0, 32] ![48, 16, 32, 64] (some (5 : M)) ![1, 1, 1, 1, 0, 1] := by decide +kernel
theorem leaf26_11 : leafValid ray26 ![32, 16, 0, 32] ![48, 32, 32, 64] (some (3 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf26_10 : leafValid ray26 ![48, 0, 0, 32] ![64, 32, 32, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
def tree26_13 : GridTree := .split 0 48 (.split 1 16 (.leaf (some (5 : M)) ![1, 1, 1, 1, 0, 1]) (.leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1])) (.leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1])
theorem valid26_13 : treeValid ray26 ![32, 0, 0, 32] ![64, 32, 32, 64] tree26_13 := ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf26_12, leaf26_11⟩, leaf26_10⟩
#print axioms valid26_13
end MathProofs.ConcaveCoverage.Box
