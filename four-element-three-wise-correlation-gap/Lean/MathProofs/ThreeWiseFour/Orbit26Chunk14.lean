import MathProofs.ThreeWiseFour.Orbit26Ray

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
theorem leaf26_9 : leafValid ray26 ![32, 0, 32, 0] ![48, 16, 64, 32] (some (5 : M)) ![1, 1, 1, 0, 1, 1] := by decide +kernel
theorem leaf26_8 : leafValid ray26 ![32, 16, 32, 0] ![48, 32, 64, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf26_7 : leafValid ray26 ![48, 0, 32, 0] ![64, 32, 64, 32] (some (0 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf26_6 : leafValid ray26 ![32, 0, 32, 32] ![64, 32, 64, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
def tree26_14 : GridTree := .split 3 32 (.split 0 48 (.split 1 16 (.leaf (some (5 : M)) ![1, 1, 1, 0, 1, 1]) (.leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1])) (.leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1])) (.leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1])
theorem valid26_14 : treeValid ray26 ![32, 0, 32, 0] ![64, 32, 64, 64] tree26_14 := ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf26_9, leaf26_8⟩, leaf26_7⟩, leaf26_6⟩
#print axioms valid26_14
end MathProofs.ConcaveCoverage.Box
