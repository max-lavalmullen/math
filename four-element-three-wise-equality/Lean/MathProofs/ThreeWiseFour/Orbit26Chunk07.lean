import MathProofs.ThreeWiseFour.Orbit26Ray

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
theorem leaf26_51 : leafValid ray26 ![0, 32, 0, 32] ![16, 48, 32, 64] (some (0 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_50 : leafValid ray26 ![0, 48, 0, 32] ![16, 64, 32, 64] (some (0 : M)) ![1, 1, 0, 1, 1, 1] := by decide +kernel
theorem leaf26_49 : leafValid ray26 ![16, 32, 0, 32] ![24, 48, 16, 48] (some (0 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_48 : leafValid ray26 ![24, 32, 0, 32] ![32, 48, 16, 48] (some (3 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf26_47 : leafValid ray26 ![16, 32, 0, 48] ![32, 48, 16, 64] (some (0 : M)) ![1, 1, 1, 1, 0, 1] := by decide +kernel
theorem leaf26_46 : leafValid ray26 ![16, 32, 16, 32] ![32, 48, 32, 64] (some (10 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf26_45 : leafValid ray26 ![16, 48, 0, 32] ![32, 64, 32, 64] (some (3 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
def tree26_7 : GridTree := .split 0 16 (.split 1 48 (.leaf (some (0 : M)) ![0, 2, 1, 1, 1, 1]) (.leaf (some (0 : M)) ![1, 1, 0, 1, 1, 1])) (.split 1 48 (.split 2 16 (.split 3 48 (.split 0 24 (.leaf (some (0 : M)) ![0, 2, 1, 1, 1, 1]) (.leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1])) (.leaf (some (0 : M)) ![1, 1, 1, 1, 0, 1])) (.leaf (some (10 : M)) ![2, 0, 0, 0, 0, 1])) (.leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]))
theorem valid26_7 : treeValid ray26 ![0, 32, 0, 32] ![32, 64, 32, 64] tree26_7 := ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf26_51, leaf26_50⟩, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf26_49, leaf26_48⟩, leaf26_47⟩, leaf26_46⟩, leaf26_45⟩⟩
#print axioms valid26_7
end MathProofs.ConcaveCoverage.Box
