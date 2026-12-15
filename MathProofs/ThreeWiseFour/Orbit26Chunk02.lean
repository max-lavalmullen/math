import MathProofs.ThreeWiseFour.Orbit26Ray

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
theorem leaf26_104 : leafValid ray26 ![16, 16, 0, 0] ![32, 32, 16, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_103 : leafValid ray26 ![16, 16, 16, 0] ![32, 32, 32, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_102 : leafValid ray26 ![16, 16, 16, 16] ![24, 32, 32, 32] (some (9 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_101 : leafValid ray26 ![24, 16, 16, 16] ![32, 24, 24, 32] (some (6 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_100 : leafValid ray26 ![24, 16, 24, 16] ![32, 24, 32, 24] (some (5 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_99 : leafValid ray26 ![24, 16, 24, 24] ![28, 24, 32, 32] (some (12 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_98 : leafValid ray26 ![28, 16, 24, 24] ![32, 24, 32, 32] (some (5 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf26_97 : leafValid ray26 ![24, 24, 16, 16] ![32, 32, 24, 24] (some (3 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_96 : leafValid ray26 ![24, 24, 16, 24] ![28, 32, 24, 32] (some (10 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_95 : leafValid ray26 ![28, 24, 16, 24] ![32, 32, 24, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf26_94 : leafValid ray26 ![24, 24, 24, 16] ![28, 32, 32, 24] (some (9 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf26_93 : leafValid ray26 ![28, 24, 24, 16] ![32, 32, 32, 24] (some (3 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf26_92 : leafValid ray26 ![24, 24, 24, 24] ![32, 32, 32, 32] (some (15 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
def tree26_2 : GridTree := .split 2 16 (.leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]) (.split 3 16 (.leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]) (.split 0 24 (.leaf (some (9 : M)) ![0, 2, 1, 1, 1, 1]) (.split 1 24 (.split 2 24 (.leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]) (.split 3 24 (.leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]) (.split 0 28 (.leaf (some (12 : M)) ![0, 2, 1, 1, 1, 1]) (.leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1])))) (.split 2 24 (.split 3 24 (.leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]) (.split 0 28 (.leaf (some (10 : M)) ![0, 2, 1, 1, 1, 1]) (.leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]))) (.split 3 24 (.split 0 28 (.leaf (some (9 : M)) ![0, 2, 1, 1, 1, 1]) (.leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1])) (.leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]))))))
theorem valid26_2 : treeValid ray26 ![16, 16, 0, 0] ![32, 32, 32, 32] tree26_2 := ⟨by decide +kernel, by decide +kernel, leaf26_104, ⟨by decide +kernel, by decide +kernel, leaf26_103, ⟨by decide +kernel, by decide +kernel, leaf26_102, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf26_101, ⟨by decide +kernel, by decide +kernel, leaf26_100, ⟨by decide +kernel, by decide +kernel, leaf26_99, leaf26_98⟩⟩⟩, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf26_97, ⟨by decide +kernel, by decide +kernel, leaf26_96, leaf26_95⟩⟩, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf26_94, leaf26_93⟩, leaf26_92⟩⟩⟩⟩⟩⟩
#print axioms valid26_2
end MathProofs.ConcaveCoverage.Box
