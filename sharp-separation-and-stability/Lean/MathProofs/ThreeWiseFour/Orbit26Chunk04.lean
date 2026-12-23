import MathProofs.ThreeWiseFour.Orbit26Ray

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
theorem leaf26_80 : leafValid ray26 ![0, 0, 32, 0] ![16, 32, 64, 32] (some (5 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_79 : leafValid ray26 ![16, 0, 32, 0] ![32, 16, 64, 32] (some (12 : M)) ![1, 1, 1, 0, 1, 1] := by decide +kernel
theorem leaf26_78 : leafValid ray26 ![16, 16, 32, 0] ![32, 32, 48, 16] (some (9 : M)) ![1, 1, 1, 0, 1, 1] := by decide +kernel
theorem leaf26_77 : leafValid ray26 ![16, 16, 32, 16] ![24, 24, 48, 32] (some (5 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_76 : leafValid ray26 ![16, 24, 32, 16] ![24, 32, 40, 32] (some (9 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_75 : leafValid ray26 ![16, 24, 40, 16] ![24, 32, 48, 32] (some (9 : M)) ![1, 1, 1, 0, 1, 1] := by decide +kernel
theorem leaf26_74 : leafValid ray26 ![24, 16, 32, 16] ![32, 24, 40, 24] (some (15 : M)) ![1, 1, 1, 0, 1, 1] := by decide +kernel
theorem leaf26_73 : leafValid ray26 ![24, 16, 32, 24] ![32, 24, 40, 32] (some (5 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf26_72 : leafValid ray26 ![24, 16, 40, 16] ![32, 24, 48, 32] (some (5 : M)) ![1, 1, 1, 0, 1, 1] := by decide +kernel
theorem leaf26_71 : leafValid ray26 ![24, 24, 32, 16] ![32, 32, 48, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf26_70 : leafValid ray26 ![16, 16, 48, 0] ![32, 32, 64, 32] (some (0 : M)) ![1, 1, 1, 0, 1, 1] := by decide +kernel
def tree26_4 : GridTree := .split 0 16 (.leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]) (.split 1 16 (.leaf (some (12 : M)) ![1, 1, 1, 0, 1, 1]) (.split 2 48 (.split 3 16 (.leaf (some (9 : M)) ![1, 1, 1, 0, 1, 1]) (.split 0 24 (.split 1 24 (.leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]) (.split 2 40 (.leaf (some (9 : M)) ![0, 2, 1, 1, 1, 1]) (.leaf (some (9 : M)) ![1, 1, 1, 0, 1, 1]))) (.split 1 24 (.split 2 40 (.split 3 24 (.leaf (some (15 : M)) ![1, 1, 1, 0, 1, 1]) (.leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1])) (.leaf (some (5 : M)) ![1, 1, 1, 0, 1, 1])) (.leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1])))) (.leaf (some (0 : M)) ![1, 1, 1, 0, 1, 1])))
theorem valid26_4 : treeValid ray26 ![0, 0, 32, 0] ![32, 32, 64, 32] tree26_4 := ⟨by decide +kernel, by decide +kernel, leaf26_80, ⟨by decide +kernel, by decide +kernel, leaf26_79, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf26_78, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf26_77, ⟨by decide +kernel, by decide +kernel, leaf26_76, leaf26_75⟩⟩, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf26_74, leaf26_73⟩, leaf26_72⟩, leaf26_71⟩⟩⟩, leaf26_70⟩⟩⟩
#print axioms valid26_4
end MathProofs.ConcaveCoverage.Box
