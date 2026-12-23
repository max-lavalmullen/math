import MathProofs.ThreeWiseFour.Orbit26Ray

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
theorem leaf26_91 : leafValid ray26 ![0, 0, 0, 32] ![16, 32, 32, 64] (some (6 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_90 : leafValid ray26 ![16, 0, 0, 32] ![32, 16, 32, 64] (some (12 : M)) ![1, 1, 1, 1, 0, 1] := by decide +kernel
theorem leaf26_89 : leafValid ray26 ![16, 16, 0, 32] ![32, 32, 16, 64] (some (10 : M)) ![1, 1, 1, 1, 0, 1] := by decide +kernel
theorem leaf26_88 : leafValid ray26 ![16, 16, 16, 32] ![24, 24, 32, 48] (some (6 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_87 : leafValid ray26 ![16, 24, 16, 32] ![24, 32, 24, 48] (some (6 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_86 : leafValid ray26 ![16, 24, 24, 32] ![24, 32, 32, 40] (some (10 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_85 : leafValid ray26 ![16, 24, 24, 40] ![24, 32, 32, 48] (some (6 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf26_84 : leafValid ray26 ![24, 16, 16, 32] ![32, 24, 24, 48] (some (15 : M)) ![1, 1, 1, 1, 0, 1] := by decide +kernel
theorem leaf26_83 : leafValid ray26 ![24, 16, 24, 32] ![32, 24, 32, 48] (some (5 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf26_82 : leafValid ray26 ![24, 24, 16, 32] ![32, 32, 32, 48] (some (3 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf26_81 : leafValid ray26 ![16, 16, 16, 48] ![32, 32, 32, 64] (some (0 : M)) ![1, 1, 1, 1, 0, 1] := by decide +kernel
def tree26_3 : GridTree := .split 0 16 (.leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]) (.split 1 16 (.leaf (some (12 : M)) ![1, 1, 1, 1, 0, 1]) (.split 2 16 (.leaf (some (10 : M)) ![1, 1, 1, 1, 0, 1]) (.split 3 48 (.split 0 24 (.split 1 24 (.leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]) (.split 2 24 (.leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]) (.split 3 40 (.leaf (some (10 : M)) ![0, 2, 1, 1, 1, 1]) (.leaf (some (6 : M)) ![2, 0, 0, 0, 0, 1])))) (.split 1 24 (.split 2 24 (.leaf (some (15 : M)) ![1, 1, 1, 1, 0, 1]) (.leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1])) (.leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]))) (.leaf (some (0 : M)) ![1, 1, 1, 1, 0, 1]))))
theorem valid26_3 : treeValid ray26 ![0, 0, 0, 32] ![32, 32, 32, 64] tree26_3 := ⟨by decide +kernel, by decide +kernel, leaf26_91, ⟨by decide +kernel, by decide +kernel, leaf26_90, ⟨by decide +kernel, by decide +kernel, leaf26_89, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf26_88, ⟨by decide +kernel, by decide +kernel, leaf26_87, ⟨by decide +kernel, by decide +kernel, leaf26_86, leaf26_85⟩⟩⟩, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf26_84, leaf26_83⟩, leaf26_82⟩⟩, leaf26_81⟩⟩⟩⟩
#print axioms valid26_3
end MathProofs.ConcaveCoverage.Box
