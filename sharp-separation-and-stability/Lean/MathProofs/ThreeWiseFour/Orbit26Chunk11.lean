import MathProofs.ThreeWiseFour.Orbit26Ray

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
theorem leaf26_23 : leafValid ray26 ![32, 16, 16, 0] ![40, 24, 32, 16] (some (5 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_22 : leafValid ray26 ![32, 24, 16, 0] ![40, 32, 24, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_21 : leafValid ray26 ![32, 24, 24, 0] ![40, 32, 32, 16] (some (3 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf26_20 : leafValid ray26 ![40, 16, 16, 0] ![48, 32, 32, 16] (some (3 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf26_19 : leafValid ray26 ![32, 16, 16, 16] ![36, 24, 24, 24] (some (3 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_18 : leafValid ray26 ![36, 16, 16, 16] ![40, 24, 24, 24] (some (3 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf26_17 : leafValid ray26 ![32, 16, 16, 24] ![40, 24, 24, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf26_16 : leafValid ray26 ![32, 16, 24, 16] ![40, 24, 32, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf26_15 : leafValid ray26 ![32, 24, 16, 16] ![40, 32, 32, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf26_14 : leafValid ray26 ![40, 16, 16, 16] ![48, 32, 32, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
def tree26_11 : GridTree := .split 3 16 (.split 0 40 (.split 1 24 (.leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]) (.split 2 24 (.leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]) (.leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]))) (.leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1])) (.split 0 40 (.split 1 24 (.split 2 24 (.split 3 24 (.split 0 36 (.leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]) (.leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1])) (.leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1])) (.leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1])) (.leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1])) (.leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]))
theorem valid26_11 : treeValid ray26 ![32, 16, 16, 0] ![48, 32, 32, 32] tree26_11 := ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf26_23, ⟨by decide +kernel, by decide +kernel, leaf26_22, leaf26_21⟩⟩, leaf26_20⟩, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf26_19, leaf26_18⟩, leaf26_17⟩, leaf26_16⟩, leaf26_15⟩, leaf26_14⟩⟩
#print axioms valid26_11
end MathProofs.ConcaveCoverage.Box
