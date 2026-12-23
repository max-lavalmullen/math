import MathProofs.ThreeWiseFour.Orbit26Ray

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
theorem leaf26_29 : leafValid ray26 ![32, 16, 0, 0] ![48, 32, 16, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_28 : leafValid ray26 ![32, 16, 0, 16] ![40, 24, 16, 32] (some (6 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_27 : leafValid ray26 ![32, 24, 0, 16] ![40, 32, 8, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_26 : leafValid ray26 ![32, 24, 8, 16] ![40, 32, 16, 24] (some (3 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_25 : leafValid ray26 ![32, 24, 8, 24] ![40, 32, 16, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf26_24 : leafValid ray26 ![40, 16, 0, 16] ![48, 32, 16, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
def tree26_10 : GridTree := .split 3 16 (.leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]) (.split 0 40 (.split 1 24 (.leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]) (.split 2 8 (.leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]) (.split 3 24 (.leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]) (.leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1])))) (.leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]))
theorem valid26_10 : treeValid ray26 ![32, 16, 0, 0] ![48, 32, 16, 32] tree26_10 := ⟨by decide +kernel, by decide +kernel, leaf26_29, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf26_28, ⟨by decide +kernel, by decide +kernel, leaf26_27, ⟨by decide +kernel, by decide +kernel, leaf26_26, leaf26_25⟩⟩⟩, leaf26_24⟩⟩
#print axioms valid26_10
end MathProofs.ConcaveCoverage.Box
