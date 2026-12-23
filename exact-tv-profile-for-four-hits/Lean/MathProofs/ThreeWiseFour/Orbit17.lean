import MathProofs.ThreeWiseFour.BoxGrid

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
def ray17 : Ray := ![0, 1, 1, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2]
theorem leaf17_0 : leafValid ray17 ![32, 32, 32, 0] ![64, 64, 64, 64] (some (3 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf17_1 : leafValid ray17 ![32, 32, 0, 32] ![64, 64, 32, 64] (some (3 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf17_2 : leafValid ray17 ![48, 48, 0, 0] ![64, 64, 32, 32] (some (0 : M)) ![2, 0, 0, 0, 0, 1] := by decide +kernel
theorem leaf17_3 : leafValid ray17 ![48, 32, 0, 0] ![64, 48, 32, 32] (some (0 : M)) ![0, 1, 1, 1, 1, 1] := by decide +kernel
theorem leaf17_4 : leafValid ray17 ![32, 32, 0, 0] ![48, 64, 32, 32] (some (0 : M)) ![0, 1, 1, 1, 1, 1] := by decide +kernel
theorem leaf17_5 : leafValid ray17 ![32, 0, 32, 32] ![64, 32, 64, 64] (some (0 : M)) ![1, 1, 1, 0, 0, 1] := by decide +kernel
theorem leaf17_6 : leafValid ray17 ![48, 0, 32, 0] ![64, 32, 64, 32] (some (3 : M)) ![1, 1, 1, 0, 0, 1] := by decide +kernel
theorem leaf17_7 : leafValid ray17 ![32, 16, 48, 0] ![48, 32, 64, 32] (some (0 : M)) ![1, 1, 1, 0, 0, 1] := by decide +kernel
theorem leaf17_8 : leafValid ray17 ![32, 16, 32, 0] ![48, 32, 48, 32] (some (0 : M)) ![0, 1, 1, 1, 1, 1] := by decide +kernel
theorem leaf17_9 : leafValid ray17 ![32, 0, 32, 0] ![48, 16, 64, 32] (some (0 : M)) ![0, 1, 1, 1, 1, 1] := by decide +kernel
theorem leaf17_10 : leafValid ray17 ![48, 0, 0, 32] ![64, 32, 32, 64] (some (3 : M)) ![1, 1, 1, 0, 0, 1] := by decide +kernel
theorem leaf17_11 : leafValid ray17 ![32, 16, 16, 32] ![48, 32, 32, 64] (some (3 : M)) ![1, 1, 1, 0, 0, 1] := by decide +kernel
theorem leaf17_12 : leafValid ray17 ![32, 16, 0, 32] ![48, 32, 16, 64] (some (0 : M)) ![0, 1, 1, 1, 1, 1] := by decide +kernel
theorem leaf17_13 : leafValid ray17 ![32, 0, 0, 32] ![48, 16, 32, 64] (some (0 : M)) ![0, 1, 1, 1, 1, 1] := by decide +kernel
theorem leaf17_14 : leafValid ray17 ![32, 0, 0, 0] ![64, 32, 32, 32] (some (3 : M)) ![0, 1, 1, 1, 1, 1] := by decide +kernel
theorem leaf17_15 : leafValid ray17 ![0, 32, 32, 32] ![32, 64, 64, 64] (some (0 : M)) ![1, 1, 1, 0, 0, 1] := by decide +kernel
theorem leaf17_16 : leafValid ray17 ![16, 48, 32, 0] ![32, 64, 64, 32] (some (3 : M)) ![1, 1, 1, 0, 0, 1] := by decide +kernel
theorem leaf17_17 : leafValid ray17 ![16, 32, 48, 0] ![32, 48, 64, 32] (some (0 : M)) ![1, 1, 1, 0, 0, 1] := by decide +kernel
theorem leaf17_18 : leafValid ray17 ![16, 32, 32, 0] ![32, 48, 48, 32] (some (0 : M)) ![0, 1, 1, 1, 1, 1] := by decide +kernel
theorem leaf17_19 : leafValid ray17 ![0, 32, 32, 0] ![16, 64, 64, 32] (some (0 : M)) ![0, 1, 1, 1, 1, 1] := by decide +kernel
theorem leaf17_20 : leafValid ray17 ![16, 48, 0, 32] ![32, 64, 32, 64] (some (3 : M)) ![1, 1, 1, 0, 0, 1] := by decide +kernel
theorem leaf17_21 : leafValid ray17 ![16, 32, 16, 32] ![32, 48, 32, 64] (some (3 : M)) ![1, 1, 1, 0, 0, 1] := by decide +kernel
theorem leaf17_22 : leafValid ray17 ![16, 32, 0, 32] ![32, 48, 16, 64] (some (0 : M)) ![0, 1, 1, 1, 1, 1] := by decide +kernel
theorem leaf17_23 : leafValid ray17 ![0, 32, 0, 32] ![16, 64, 32, 64] (some (0 : M)) ![0, 1, 1, 1, 1, 1] := by decide +kernel
theorem leaf17_24 : leafValid ray17 ![0, 32, 0, 0] ![32, 64, 32, 32] (some (3 : M)) ![0, 1, 1, 1, 1, 1] := by decide +kernel
theorem leaf17_25 : leafValid ray17 ![0, 0, 32, 32] ![32, 32, 64, 64] (some (5 : M)) ![1, 1, 1, 0, 0, 1] := by decide +kernel
theorem leaf17_26 : leafValid ray17 ![16, 0, 32, 0] ![32, 32, 64, 32] (some (5 : M)) ![0, 1, 1, 1, 1, 1] := by decide +kernel
theorem leaf17_27 : leafValid ray17 ![0, 16, 32, 0] ![16, 32, 64, 32] (some (5 : M)) ![0, 1, 1, 1, 1, 1] := by decide +kernel
theorem leaf17_28 : leafValid ray17 ![0, 0, 48, 0] ![16, 16, 64, 32] (some (5 : M)) ![1, 1, 1, 0, 0, 1] := by decide +kernel
theorem leaf17_29 : leafValid ray17 ![0, 0, 32, 0] ![16, 16, 48, 32] (some (5 : M)) ![0, 1, 1, 1, 1, 1] := by decide +kernel
theorem leaf17_30 : leafValid ray17 ![16, 0, 0, 32] ![32, 32, 32, 64] (some (6 : M)) ![0, 1, 1, 1, 1, 1] := by decide +kernel
theorem leaf17_31 : leafValid ray17 ![0, 16, 0, 32] ![16, 32, 32, 64] (some (6 : M)) ![0, 1, 1, 1, 1, 1] := by decide +kernel
theorem leaf17_32 : leafValid ray17 ![0, 0, 16, 48] ![16, 16, 32, 64] (some (5 : M)) ![1, 1, 1, 0, 0, 1] := by decide +kernel
theorem leaf17_33 : leafValid ray17 ![0, 0, 16, 32] ![16, 16, 32, 48] (some (5 : M)) ![0, 1, 1, 1, 1, 1] := by decide +kernel
theorem leaf17_34 : leafValid ray17 ![0, 0, 0, 32] ![16, 16, 16, 64] (some (5 : M)) ![0, 1, 1, 1, 1, 1] := by decide +kernel
theorem leaf17_35 : leafValid ray17 ![0, 0, 0, 0] ![32, 32, 32, 32] (some (5 : M)) ![0, 1, 1, 1, 1, 1] := by decide +kernel
def tree17 : GridTree := .split 0 32 (.split 1 32 (.split 2 32 (.split 3 32 (.leaf (some (5 : M)) ![0, 1, 1, 1, 1, 1]) (.split 0 16 (.split 1 16 (.split 2 16 (.leaf (some (5 : M)) ![0, 1, 1, 1, 1, 1]) (.split 3 48 (.leaf (some (5 : M)) ![0, 1, 1, 1, 1, 1]) (.leaf (some (5 : M)) ![1, 1, 1, 0, 0, 1]))) (.leaf (some (6 : M)) ![0, 1, 1, 1, 1, 1])) (.leaf (some (6 : M)) ![0, 1, 1, 1, 1, 1]))) (.split 3 32 (.split 0 16 (.split 1 16 (.split 2 48 (.leaf (some (5 : M)) ![0, 1, 1, 1, 1, 1]) (.leaf (some (5 : M)) ![1, 1, 1, 0, 0, 1])) (.leaf (some (5 : M)) ![0, 1, 1, 1, 1, 1])) (.leaf (some (5 : M)) ![0, 1, 1, 1, 1, 1])) (.leaf (some (5 : M)) ![1, 1, 1, 0, 0, 1]))) (.split 2 32 (.split 3 32 (.leaf (some (3 : M)) ![0, 1, 1, 1, 1, 1]) (.split 0 16 (.leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]) (.split 1 48 (.split 2 16 (.leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]) (.leaf (some (3 : M)) ![1, 1, 1, 0, 0, 1])) (.leaf (some (3 : M)) ![1, 1, 1, 0, 0, 1])))) (.split 3 32 (.split 0 16 (.leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]) (.split 1 48 (.split 2 48 (.leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]) (.leaf (some (0 : M)) ![1, 1, 1, 0, 0, 1])) (.leaf (some (3 : M)) ![1, 1, 1, 0, 0, 1]))) (.leaf (some (0 : M)) ![1, 1, 1, 0, 0, 1])))) (.split 1 32 (.split 2 32 (.split 3 32 (.leaf (some (3 : M)) ![0, 1, 1, 1, 1, 1]) (.split 0 48 (.split 1 16 (.leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]) (.split 2 16 (.leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]) (.leaf (some (3 : M)) ![1, 1, 1, 0, 0, 1]))) (.leaf (some (3 : M)) ![1, 1, 1, 0, 0, 1]))) (.split 3 32 (.split 0 48 (.split 1 16 (.leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]) (.split 2 48 (.leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]) (.leaf (some (0 : M)) ![1, 1, 1, 0, 0, 1]))) (.leaf (some (3 : M)) ![1, 1, 1, 0, 0, 1])) (.leaf (some (0 : M)) ![1, 1, 1, 0, 0, 1]))) (.split 2 32 (.split 3 32 (.split 0 48 (.leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]) (.split 1 48 (.leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]) (.leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]))) (.leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1])) (.leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1])))
theorem tree17_valid : treeValid ray17 (fun _ => 0) (fun _ => 64) tree17 := ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf17_35, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf17_34, ⟨by decide +kernel, by decide +kernel, leaf17_33, leaf17_32⟩⟩, leaf17_31⟩, leaf17_30⟩⟩, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf17_29, leaf17_28⟩, leaf17_27⟩, leaf17_26⟩, leaf17_25⟩⟩, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf17_24, ⟨by decide +kernel, by decide +kernel, leaf17_23, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf17_22, leaf17_21⟩, leaf17_20⟩⟩⟩, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf17_19, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf17_18, leaf17_17⟩, leaf17_16⟩⟩, leaf17_15⟩⟩⟩, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf17_14, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf17_13, ⟨by decide +kernel, by decide +kernel, leaf17_12, leaf17_11⟩⟩, leaf17_10⟩⟩, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf17_9, ⟨by decide +kernel, by decide +kernel, leaf17_8, leaf17_7⟩⟩, leaf17_6⟩, leaf17_5⟩⟩, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel, leaf17_4, ⟨by decide +kernel, by decide +kernel, leaf17_3, leaf17_2⟩⟩, leaf17_1⟩, leaf17_0⟩⟩⟩
#print axioms tree17_valid
end MathProofs.ConcaveCoverage.Box
