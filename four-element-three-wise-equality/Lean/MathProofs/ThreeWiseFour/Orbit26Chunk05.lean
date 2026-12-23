import MathProofs.ThreeWiseFour.Orbit26Ray

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
theorem leaf26_69 : leafValid ray26 ![0, 0, 32, 32] ![16, 16, 64, 64] (some (0 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_68 : leafValid ray26 ![0, 16, 32, 32] ![16, 32, 48, 64] (some (0 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_67 : leafValid ray26 ![0, 16, 48, 32] ![16, 32, 64, 64] (some (0 : M)) ![1, 1, 1, 0, 1, 1] := by decide +kernel
theorem leaf26_66 : leafValid ray26 ![16, 0, 32, 32] ![24, 16, 48, 48] (some (0 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_65 : leafValid ray26 ![24, 0, 32, 32] ![32, 16, 48, 48] (some (5 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf26_64 : leafValid ray26 ![16, 0, 32, 48] ![32, 16, 48, 64] (some (0 : M)) ![1, 1, 1, 1, 0, 1] := by decide +kernel
theorem leaf26_63 : leafValid ray26 ![16, 0, 48, 32] ![32, 16, 64, 64] (some (0 : M)) ![1, 1, 1, 0, 1, 1] := by decide +kernel
theorem leaf26_62 : leafValid ray26 ![16, 16, 32, 32] ![32, 32, 64, 64] (some (12 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
def tree26_5 : GridTree := .split 0 16 (.split 1 16 (.leaf (some (0 : M)) ![0, 2, 1, 1, 1, 1]) (.split 2 48 (.leaf (some (0 : M)) ![0, 2, 1, 1, 1, 1]) (.leaf (some (0 : M)) ![1, 1, 1, 0, 1, 1]))) (.split 1 16 (.split 2 48 (.split 3 48 (.split 0 24 (.leaf (some (0 : M)) ![0, 2, 1, 1, 1, 1]) (.leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1])) (.leaf (some (0 : M)) ![1, 1, 1, 1, 0, 1])) (.leaf (some (0 : M)) ![1, 1, 1, 0, 1, 1])) (.leaf (some (12 : M)) ![2, 0, 0, 0, 0, 1]))
theorem valid26_5 : treeValid ray26 ![0, 0, 32, 32] ![32, 32, 64, 64] tree26_5 := ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf26_69, ⟨by decide +kernel, by decide +kernel, leaf26_68, leaf26_67⟩⟩, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf26_66, leaf26_65⟩, leaf26_64⟩, leaf26_63⟩, leaf26_62⟩⟩
#print axioms valid26_5
end MathProofs.ConcaveCoverage.Box
