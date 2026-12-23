import MathProofs.ThreeWiseFour.BoxGrid

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
def ray35 : Ray := ![0, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 4, 4, 4, 4]
theorem leaf35_0 : leafValid ray35 ![32, 32, 32, 0] ![64, 64, 64, 64] none ![2, 1, 1, 0, 1, 1] := by decide +kernel
theorem leaf35_1 : leafValid ray35 ![32, 32, 0, 0] ![64, 64, 32, 64] none ![1, 1, 2, 1, 1, 1] := by decide +kernel
theorem leaf35_2 : leafValid ray35 ![32, 0, 32, 0] ![64, 32, 64, 64] none ![1, 1, 2, 1, 1, 1] := by decide +kernel
theorem leaf35_3 : leafValid ray35 ![32, 0, 0, 32] ![64, 32, 32, 64] none ![1, 1, 2, 1, 1, 1] := by decide +kernel
theorem leaf35_4 : leafValid ray35 ![32, 0, 0, 0] ![64, 32, 32, 32] none ![0, 2, 2, 2, 2, 1] := by decide +kernel
theorem leaf35_5 : leafValid ray35 ![0, 32, 32, 0] ![32, 64, 64, 64] none ![1, 1, 2, 1, 1, 1] := by decide +kernel
theorem leaf35_6 : leafValid ray35 ![0, 32, 0, 32] ![32, 64, 32, 64] none ![1, 1, 2, 1, 1, 1] := by decide +kernel
theorem leaf35_7 : leafValid ray35 ![0, 32, 0, 0] ![32, 64, 32, 32] none ![0, 2, 2, 2, 2, 1] := by decide +kernel
theorem leaf35_8 : leafValid ray35 ![0, 0, 32, 32] ![32, 32, 64, 64] none ![1, 1, 2, 1, 1, 1] := by decide +kernel
theorem leaf35_9 : leafValid ray35 ![16, 0, 32, 0] ![32, 32, 64, 32] none ![1, 1, 2, 1, 1, 1] := by decide +kernel
theorem leaf35_10 : leafValid ray35 ![0, 0, 32, 0] ![16, 32, 64, 32] none ![0, 2, 2, 2, 2, 1] := by decide +kernel
theorem leaf35_11 : leafValid ray35 ![16, 0, 0, 32] ![32, 32, 32, 64] none ![1, 1, 2, 1, 1, 1] := by decide +kernel
theorem leaf35_12 : leafValid ray35 ![0, 0, 0, 32] ![16, 32, 32, 64] none ![0, 2, 2, 2, 2, 1] := by decide +kernel
theorem leaf35_13 : leafValid ray35 ![0, 0, 0, 0] ![32, 32, 32, 32] none ![0, 2, 2, 2, 2, 1] := by decide +kernel
def tree35 : GridTree := .split 0 32 (.split 1 32 (.split 2 32 (.split 3 32 (.leaf none ![0, 2, 2, 2, 2, 1]) (.split 0 16 (.leaf none ![0, 2, 2, 2, 2, 1]) (.leaf none ![1, 1, 2, 1, 1, 1]))) (.split 3 32 (.split 0 16 (.leaf none ![0, 2, 2, 2, 2, 1]) (.leaf none ![1, 1, 2, 1, 1, 1])) (.leaf none ![1, 1, 2, 1, 1, 1]))) (.split 2 32 (.split 3 32 (.leaf none ![0, 2, 2, 2, 2, 1]) (.leaf none ![1, 1, 2, 1, 1, 1])) (.leaf none ![1, 1, 2, 1, 1, 1]))) (.split 1 32 (.split 2 32 (.split 3 32 (.leaf none ![0, 2, 2, 2, 2, 1]) (.leaf none ![1, 1, 2, 1, 1, 1])) (.leaf none ![1, 1, 2, 1, 1, 1])) (.split 2 32 (.leaf none ![1, 1, 2, 1, 1, 1]) (.leaf none ![2, 1, 1, 0, 1, 1])))
theorem tree35_valid : treeValid ray35 (fun _ => 0) (fun _ => 64) tree35 := ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf35_13, ⟨by decide +kernel, by decide +kernel, leaf35_12, leaf35_11⟩⟩, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf35_10, leaf35_9⟩, leaf35_8⟩⟩, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf35_7, leaf35_6⟩, leaf35_5⟩⟩, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf35_4, leaf35_3⟩, leaf35_2⟩, ⟨by decide +kernel, by decide +kernel, leaf35_1, leaf35_0⟩⟩⟩
#print axioms tree35_valid
end MathProofs.ConcaveCoverage.Box
