import MathProofs.ThreeWiseFour.Orbit26Ray

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
theorem leaf26_44 : leafValid ray26 ![0, 32, 32, 0] ![16, 48, 64, 32] (some (0 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_43 : leafValid ray26 ![0, 48, 32, 0] ![16, 64, 64, 32] (some (0 : M)) ![1, 1, 0, 1, 1, 1] := by decide +kernel
theorem leaf26_42 : leafValid ray26 ![16, 32, 32, 0] ![24, 48, 48, 16] (some (0 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_41 : leafValid ray26 ![24, 32, 32, 0] ![32, 48, 48, 16] (some (3 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf26_40 : leafValid ray26 ![16, 32, 32, 16] ![32, 48, 48, 32] (some (9 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf26_39 : leafValid ray26 ![16, 32, 48, 0] ![32, 48, 64, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf26_38 : leafValid ray26 ![16, 48, 32, 0] ![32, 64, 64, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf26_37 : leafValid ray26 ![0, 32, 32, 32] ![32, 64, 64, 64] (some (9 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
def tree26_8 : GridTree := .split 3 32 (.split 0 16 (.split 1 48 (.leaf (some (0 : M)) ![0, 2, 1, 1, 1, 1]) (.leaf (some (0 : M)) ![1, 1, 0, 1, 1, 1])) (.split 1 48 (.split 2 48 (.split 3 16 (.split 0 24 (.leaf (some (0 : M)) ![0, 2, 1, 1, 1, 1]) (.leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1])) (.leaf (some (9 : M)) ![2, 0, 0, 0, 0, 1])) (.leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1])) (.leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]))) (.leaf (some (9 : M)) ![2, 0, 0, 0, 0, 1])
theorem valid26_8 : treeValid ray26 ![0, 32, 32, 0] ![32, 64, 64, 64] tree26_8 := ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf26_44, leaf26_43⟩, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf26_42, leaf26_41⟩, leaf26_40⟩, leaf26_39⟩, leaf26_38⟩⟩, leaf26_37⟩
#print axioms valid26_8
end MathProofs.ConcaveCoverage.Box
