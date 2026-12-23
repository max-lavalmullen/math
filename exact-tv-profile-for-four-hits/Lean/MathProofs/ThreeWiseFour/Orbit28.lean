import MathProofs.ThreeWiseFour.BoxGrid

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
def ray28 : Ray := ![0, 1, 1, 2, 1, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3]
theorem leaf28_0 : leafValid ray28 ![32, 32, 32, 0] ![64, 64, 64, 64] (some (0 : M)) ![2, 1, 0, 0, 1, 1] := by decide +kernel
theorem leaf28_1 : leafValid ray28 ![32, 32, 0, 32] ![64, 64, 32, 64] (some (0 : M)) ![2, 1, 0, 1, 0, 1] := by decide +kernel
theorem leaf28_2 : leafValid ray28 ![32, 32, 0, 0] ![64, 64, 32, 32] (some (0 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf28_3 : leafValid ray28 ![32, 0, 32, 32] ![64, 32, 64, 64] (some (0 : M)) ![2, 1, 1, 0, 0, 1] := by decide +kernel
theorem leaf28_4 : leafValid ray28 ![32, 0, 32, 0] ![64, 32, 64, 32] (some (0 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf28_5 : leafValid ray28 ![32, 0, 0, 0] ![64, 32, 32, 64] (some (3 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
theorem leaf28_6 : leafValid ray28 ![0, 0, 0, 0] ![32, 64, 64, 64] (some (9 : M)) ![0, 2, 1, 1, 1, 1] := by decide +kernel
def tree28 : GridTree := .split 0 32 (.leaf (some (9 : M)) ![0, 2, 1, 1, 1, 1]) (.split 1 32 (.split 2 32 (.leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]) (.split 3 32 (.leaf (some (0 : M)) ![0, 2, 1, 1, 1, 1]) (.leaf (some (0 : M)) ![2, 1, 1, 0, 0, 1]))) (.split 2 32 (.split 3 32 (.leaf (some (0 : M)) ![0, 2, 1, 1, 1, 1]) (.leaf (some (0 : M)) ![2, 1, 0, 1, 0, 1])) (.leaf (some (0 : M)) ![2, 1, 0, 0, 1, 1])))
theorem tree28_valid : treeValid ray28 (fun _ => 0) (fun _ => 64) tree28 := ⟨by decide +kernel, by decide +kernel, leaf28_6, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf28_5, ⟨by decide +kernel, by decide +kernel, leaf28_4, leaf28_3⟩⟩, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf28_2, leaf28_1⟩, leaf28_0⟩⟩⟩
#print axioms tree28_valid
end MathProofs.ConcaveCoverage.Box
