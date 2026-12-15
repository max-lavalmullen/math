import MathProofs.ThreeWiseFour.Orbit26Ray

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
theorem leaf26_5 : leafValid ray26 ![32, 32, 0, 0] ![48, 48, 16, 32] (some (3 : M)) ![1, 1, 0, 1, 1, 1] := by decide +kernel
theorem leaf26_4 : leafValid ray26 ![32, 32, 16, 0] ![48, 48, 32, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf26_3 : leafValid ray26 ![32, 48, 0, 0] ![48, 64, 32, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf26_2 : leafValid ray26 ![48, 32, 0, 0] ![64, 64, 32, 32] (some (0 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf26_1 : leafValid ray26 ![32, 32, 0, 32] ![64, 64, 32, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf26_0 : leafValid ray26 ![32, 32, 32, 0] ![64, 64, 64, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
def tree26_15 : GridTree := .split 2 32 (.split 3 32 (.split 0 48 (.split 1 48 (.split 2 16 (.leaf (some (3 : M)) ![1, 1, 0, 1, 1, 1]) (.leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1])) (.leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1])) (.leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1])) (.leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1])) (.leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1])
theorem valid26_15 : treeValid ray26 ![32, 32, 0, 0] ![64, 64, 64, 64] tree26_15 := ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf26_5, leaf26_4⟩, leaf26_3⟩, leaf26_2⟩, leaf26_1⟩, leaf26_0⟩
#print axioms valid26_15
end MathProofs.ConcaveCoverage.Box
