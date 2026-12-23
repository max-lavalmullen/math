import MathProofs.ThreeWiseFour.Orbit26Ray

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
theorem leaf26_61 : leafValid ray26 ![0, 32, 0, 0] ![16, 64, 32, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_60 : leafValid ray26 ![16, 32, 0, 0] ![32, 48, 16, 32] (some (10 : M)) ![1, 1, 0, 1, 1, 1] := by decide +kernel
theorem leaf26_59 : leafValid ray26 ![16, 32, 16, 0] ![32, 48, 32, 16] (some (9 : M)) ![1, 1, 0, 1, 1, 1] := by decide +kernel
theorem leaf26_58 : leafValid ray26 ![16, 32, 16, 16] ![24, 40, 32, 32] (some (9 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_57 : leafValid ray26 ![16, 40, 16, 16] ![24, 48, 32, 32] (some (9 : M)) ![1, 1, 0, 1, 1, 1] := by decide +kernel
theorem leaf26_56 : leafValid ray26 ![24, 32, 16, 16] ![32, 40, 24, 24] (some (15 : M)) ![1, 1, 0, 1, 1, 1] := by decide +kernel
theorem leaf26_55 : leafValid ray26 ![24, 32, 16, 24] ![32, 40, 24, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf26_54 : leafValid ray26 ![24, 32, 24, 16] ![32, 40, 32, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf26_53 : leafValid ray26 ![24, 40, 16, 16] ![32, 48, 32, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf26_52 : leafValid ray26 ![16, 48, 0, 0] ![32, 64, 32, 32] (some (0 : M)) ![1, 1, 0, 1, 1, 1] := by decide +kernel
def tree26_6 : GridTree := .split 0 16 (.leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]) (.split 1 48 (.split 2 16 (.leaf (some (10 : M)) ![1, 1, 0, 1, 1, 1]) (.split 3 16 (.leaf (some (9 : M)) ![1, 1, 0, 1, 1, 1]) (.split 0 24 (.split 1 40 (.leaf (some (9 : M)) ![0, 2, 1, 1, 1, 1]) (.leaf (some (9 : M)) ![1, 1, 0, 1, 1, 1])) (.split 1 40 (.split 2 24 (.split 3 24 (.leaf (some (15 : M)) ![1, 1, 0, 1, 1, 1]) (.leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1])) (.leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1])) (.leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]))))) (.leaf (some (0 : M)) ![1, 1, 0, 1, 1, 1]))
theorem valid26_6 : treeValid ray26 ![0, 32, 0, 0] ![32, 64, 32, 32] tree26_6 := ⟨by decide +kernel, by decide +kernel, leaf26_61, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf26_60, ⟨by decide +kernel, by decide +kernel, leaf26_59, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf26_58, leaf26_57⟩, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf26_56, leaf26_55⟩, leaf26_54⟩, leaf26_53⟩⟩⟩⟩, leaf26_52⟩⟩
#print axioms valid26_6
end MathProofs.ConcaveCoverage.Box
