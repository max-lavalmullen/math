import MathProofs.ThreeWiseFour.Orbit26Ray

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
theorem leaf26_36 : leafValid ray26 ![32, 0, 0, 0] ![48, 16, 16, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_35 : leafValid ray26 ![32, 0, 16, 0] ![48, 16, 32, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_34 : leafValid ray26 ![32, 0, 16, 16] ![40, 8, 32, 32] (some (5 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_33 : leafValid ray26 ![32, 8, 16, 16] ![40, 16, 24, 32] (some (6 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_32 : leafValid ray26 ![32, 8, 24, 16] ![40, 16, 32, 24] (some (5 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_31 : leafValid ray26 ![32, 8, 24, 24] ![40, 16, 32, 32] (some (5 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf26_30 : leafValid ray26 ![40, 0, 16, 16] ![48, 16, 32, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
def tree26_9 : GridTree := .split 2 16 (.leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]) (.split 3 16 (.leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]) (.split 0 40 (.split 1 8 (.leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]) (.split 2 24 (.leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]) (.split 3 24 (.leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]) (.leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1])))) (.leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1])))
theorem valid26_9 : treeValid ray26 ![32, 0, 0, 0] ![48, 16, 32, 32] tree26_9 := ⟨by decide +kernel, by decide +kernel, leaf26_36, ⟨by decide +kernel, by decide +kernel, leaf26_35, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf26_34, ⟨by decide +kernel, by decide +kernel, leaf26_33, ⟨by decide +kernel, by decide +kernel, leaf26_32, leaf26_31⟩⟩⟩, leaf26_30⟩⟩⟩
#print axioms valid26_9
end MathProofs.ConcaveCoverage.Box
