import MathProofs.ThreeWiseSharp.Ray17

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf17_38 : GridTree := .leaf (some (3 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_38_ok : tree19 sharpRay17 (1 : ℤ) ![0, 32, 0, 0] ![32, 64, 32, 32] sharpLeaf17_38 := by
  change leaf19 sharpRay17 (1 : ℤ) ![0, 32, 0, 0] ![32, 64, 32, 32] (some (3 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf17_37 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_37_ok : tree19 sharpRay17 (1 : ℤ) ![0, 32, 0, 32] ![16, 64, 32, 64] sharpLeaf17_37 := by
  change leaf19 sharpRay17 (1 : ℤ) ![0, 32, 0, 32] ![16, 64, 32, 64] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf17_36 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_36_ok : tree19 sharpRay17 (1 : ℤ) ![16, 32, 0, 32] ![32, 48, 16, 64] sharpLeaf17_36 := by
  change leaf19 sharpRay17 (1 : ℤ) ![16, 32, 0, 32] ![32, 48, 16, 64] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf17_35 : GridTree := .leaf (some (3 : M)) ![1, 1, 1, 0, 0, 1]
theorem sharpLeaf17_35_ok : tree19 sharpRay17 (1 : ℤ) ![16, 32, 16, 32] ![32, 48, 32, 64] sharpLeaf17_35 := by
  change leaf19 sharpRay17 (1 : ℤ) ![16, 32, 16, 32] ![32, 48, 32, 64] (some (3 : M)) ![1, 1, 1, 0, 0, 1]
  decide +kernel

def sharpSub17_2_4 : GridTree := .split 2 16 sharpLeaf17_36 sharpLeaf17_35
theorem sharpSub17_2_4_ok : tree19 sharpRay17 (1 : ℤ) ![16, 32, 0, 32] ![32, 48, 32, 64] sharpSub17_2_4 := by
  change (![16, 32, 0, 32] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![32, 48, 32, 64] : IV) (2 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![16, 32, 0, 32] (Function.update ![32, 48, 32, 64] (2 : I) 16) sharpLeaf17_36 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![16, 32, 0, 32] (2 : I) 16) ![32, 48, 32, 64] sharpLeaf17_35
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 32, 64] : IV) (2 : I) 16 = ![32, 48, 16, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_36_ok
  · have eq : Function.update (![16, 32, 0, 32] : IV) (2 : I) 16 = ![16, 32, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_35_ok

def sharpLeaf17_34 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_34_ok : tree19 sharpRay17 (1 : ℤ) ![16, 48, 0, 32] ![32, 64, 16, 64] sharpLeaf17_34 := by
  change leaf19 sharpRay17 (1 : ℤ) ![16, 48, 0, 32] ![32, 64, 16, 64] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf17_33 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 0, 0, 1]
theorem sharpLeaf17_33_ok : tree19 sharpRay17 (1 : ℤ) ![16, 48, 16, 32] ![32, 64, 32, 64] sharpLeaf17_33 := by
  change leaf19 sharpRay17 (1 : ℤ) ![16, 48, 16, 32] ![32, 64, 32, 64] (some (0 : M)) ![1, 1, 1, 0, 0, 1]
  decide +kernel

def sharpSub17_2_7 : GridTree := .split 2 16 sharpLeaf17_34 sharpLeaf17_33
theorem sharpSub17_2_7_ok : tree19 sharpRay17 (1 : ℤ) ![16, 48, 0, 32] ![32, 64, 32, 64] sharpSub17_2_7 := by
  change (![16, 48, 0, 32] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![32, 64, 32, 64] : IV) (2 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![16, 48, 0, 32] (Function.update ![32, 64, 32, 64] (2 : I) 16) sharpLeaf17_34 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![16, 48, 0, 32] (2 : I) 16) ![32, 64, 32, 64] sharpLeaf17_33
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 32, 64] : IV) (2 : I) 16 = ![32, 64, 16, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_34_ok
  · have eq : Function.update (![16, 48, 0, 32] : IV) (2 : I) 16 = ![16, 48, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_33_ok

def sharpSub17_2_8 : GridTree := .split 1 48 sharpSub17_2_4 sharpSub17_2_7
theorem sharpSub17_2_8_ok : tree19 sharpRay17 (1 : ℤ) ![16, 32, 0, 32] ![32, 64, 32, 64] sharpSub17_2_8 := by
  change (![16, 32, 0, 32] : IV) (1 : I) ≤ 48 ∧ 48 ≤ (![32, 64, 32, 64] : IV) (1 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![16, 32, 0, 32] (Function.update ![32, 64, 32, 64] (1 : I) 48) sharpSub17_2_4 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![16, 32, 0, 32] (1 : I) 48) ![32, 64, 32, 64] sharpSub17_2_7
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 32, 64] : IV) (1 : I) 48 = ![32, 48, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_2_4_ok
  · have eq : Function.update (![16, 32, 0, 32] : IV) (1 : I) 48 = ![16, 48, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_2_7_ok

def sharpSub17_2_9 : GridTree := .split 0 16 sharpLeaf17_37 sharpSub17_2_8
theorem sharpSub17_2_9_ok : tree19 sharpRay17 (1 : ℤ) ![0, 32, 0, 32] ![32, 64, 32, 64] sharpSub17_2_9 := by
  change (![0, 32, 0, 32] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 64, 32, 64] : IV) (0 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![0, 32, 0, 32] (Function.update ![32, 64, 32, 64] (0 : I) 16) sharpLeaf17_37 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![0, 32, 0, 32] (0 : I) 16) ![32, 64, 32, 64] sharpSub17_2_8
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 32, 64] : IV) (0 : I) 16 = ![16, 64, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_37_ok
  · have eq : Function.update (![0, 32, 0, 32] : IV) (0 : I) 16 = ![16, 32, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_2_8_ok

def sharpSub17_2_10 : GridTree := .split 3 32 sharpLeaf17_38 sharpSub17_2_9
theorem sharpSub17_2_10_ok : tree19 sharpRay17 (1 : ℤ) ![0, 32, 0, 0] ![32, 64, 32, 64] sharpSub17_2_10 := by
  change (![0, 32, 0, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![32, 64, 32, 64] : IV) (3 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![0, 32, 0, 0] (Function.update ![32, 64, 32, 64] (3 : I) 32) sharpLeaf17_38 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![0, 32, 0, 0] (3 : I) 32) ![32, 64, 32, 64] sharpSub17_2_9
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 32, 64] : IV) (3 : I) 32 = ![32, 64, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_38_ok
  · have eq : Function.update (![0, 32, 0, 0] : IV) (3 : I) 32 = ![0, 32, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_2_9_ok

def sharpLeaf17_32 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_32_ok : tree19 sharpRay17 (1 : ℤ) ![0, 32, 32, 0] ![16, 64, 64, 32] sharpLeaf17_32 := by
  change leaf19 sharpRay17 (1 : ℤ) ![0, 32, 32, 0] ![16, 64, 64, 32] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf17_31 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_31_ok : tree19 sharpRay17 (1 : ℤ) ![16, 32, 32, 0] ![32, 48, 48, 32] sharpLeaf17_31 := by
  change leaf19 sharpRay17 (1 : ℤ) ![16, 32, 32, 0] ![32, 48, 48, 32] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf17_30 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 0, 0, 1]
theorem sharpLeaf17_30_ok : tree19 sharpRay17 (1 : ℤ) ![16, 32, 48, 0] ![32, 48, 64, 32] sharpLeaf17_30 := by
  change leaf19 sharpRay17 (1 : ℤ) ![16, 32, 48, 0] ![32, 48, 64, 32] (some (0 : M)) ![1, 1, 1, 0, 0, 1]
  decide +kernel

def sharpSub17_2_14 : GridTree := .split 2 48 sharpLeaf17_31 sharpLeaf17_30
theorem sharpSub17_2_14_ok : tree19 sharpRay17 (1 : ℤ) ![16, 32, 32, 0] ![32, 48, 64, 32] sharpSub17_2_14 := by
  change (![16, 32, 32, 0] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![32, 48, 64, 32] : IV) (2 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![16, 32, 32, 0] (Function.update ![32, 48, 64, 32] (2 : I) 48) sharpLeaf17_31 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![16, 32, 32, 0] (2 : I) 48) ![32, 48, 64, 32] sharpLeaf17_30
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 64, 32] : IV) (2 : I) 48 = ![32, 48, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_31_ok
  · have eq : Function.update (![16, 32, 32, 0] : IV) (2 : I) 48 = ![16, 32, 48, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_30_ok

def sharpLeaf17_29 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_29_ok : tree19 sharpRay17 (1 : ℤ) ![16, 48, 32, 0] ![32, 64, 48, 32] sharpLeaf17_29 := by
  change leaf19 sharpRay17 (1 : ℤ) ![16, 48, 32, 0] ![32, 64, 48, 32] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf17_28 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 0, 0, 1]
theorem sharpLeaf17_28_ok : tree19 sharpRay17 (1 : ℤ) ![16, 48, 48, 0] ![32, 64, 64, 32] sharpLeaf17_28 := by
  change leaf19 sharpRay17 (1 : ℤ) ![16, 48, 48, 0] ![32, 64, 64, 32] (some (0 : M)) ![1, 1, 1, 0, 0, 1]
  decide +kernel

def sharpSub17_2_17 : GridTree := .split 2 48 sharpLeaf17_29 sharpLeaf17_28
theorem sharpSub17_2_17_ok : tree19 sharpRay17 (1 : ℤ) ![16, 48, 32, 0] ![32, 64, 64, 32] sharpSub17_2_17 := by
  change (![16, 48, 32, 0] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![32, 64, 64, 32] : IV) (2 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![16, 48, 32, 0] (Function.update ![32, 64, 64, 32] (2 : I) 48) sharpLeaf17_29 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![16, 48, 32, 0] (2 : I) 48) ![32, 64, 64, 32] sharpLeaf17_28
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 32] : IV) (2 : I) 48 = ![32, 64, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_29_ok
  · have eq : Function.update (![16, 48, 32, 0] : IV) (2 : I) 48 = ![16, 48, 48, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_28_ok

def sharpSub17_2_18 : GridTree := .split 1 48 sharpSub17_2_14 sharpSub17_2_17
theorem sharpSub17_2_18_ok : tree19 sharpRay17 (1 : ℤ) ![16, 32, 32, 0] ![32, 64, 64, 32] sharpSub17_2_18 := by
  change (![16, 32, 32, 0] : IV) (1 : I) ≤ 48 ∧ 48 ≤ (![32, 64, 64, 32] : IV) (1 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![16, 32, 32, 0] (Function.update ![32, 64, 64, 32] (1 : I) 48) sharpSub17_2_14 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![16, 32, 32, 0] (1 : I) 48) ![32, 64, 64, 32] sharpSub17_2_17
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 32] : IV) (1 : I) 48 = ![32, 48, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_2_14_ok
  · have eq : Function.update (![16, 32, 32, 0] : IV) (1 : I) 48 = ![16, 48, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_2_17_ok

def sharpSub17_2_19 : GridTree := .split 0 16 sharpLeaf17_32 sharpSub17_2_18
theorem sharpSub17_2_19_ok : tree19 sharpRay17 (1 : ℤ) ![0, 32, 32, 0] ![32, 64, 64, 32] sharpSub17_2_19 := by
  change (![0, 32, 32, 0] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 64, 64, 32] : IV) (0 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![0, 32, 32, 0] (Function.update ![32, 64, 64, 32] (0 : I) 16) sharpLeaf17_32 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![0, 32, 32, 0] (0 : I) 16) ![32, 64, 64, 32] sharpSub17_2_18
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 32] : IV) (0 : I) 16 = ![16, 64, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_32_ok
  · have eq : Function.update (![0, 32, 32, 0] : IV) (0 : I) 16 = ![16, 32, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_2_18_ok

def sharpLeaf17_27 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 0, 0, 1]
theorem sharpLeaf17_27_ok : tree19 sharpRay17 (1 : ℤ) ![0, 32, 32, 32] ![32, 64, 64, 64] sharpLeaf17_27 := by
  change leaf19 sharpRay17 (1 : ℤ) ![0, 32, 32, 32] ![32, 64, 64, 64] (some (0 : M)) ![1, 1, 1, 0, 0, 1]
  decide +kernel

def sharpSub17_2_21 : GridTree := .split 3 32 sharpSub17_2_19 sharpLeaf17_27
theorem sharpSub17_2_21_ok : tree19 sharpRay17 (1 : ℤ) ![0, 32, 32, 0] ![32, 64, 64, 64] sharpSub17_2_21 := by
  change (![0, 32, 32, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![32, 64, 64, 64] : IV) (3 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![0, 32, 32, 0] (Function.update ![32, 64, 64, 64] (3 : I) 32) sharpSub17_2_19 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![0, 32, 32, 0] (3 : I) 32) ![32, 64, 64, 64] sharpLeaf17_27
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 64] : IV) (3 : I) 32 = ![32, 64, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_2_19_ok
  · have eq : Function.update (![0, 32, 32, 0] : IV) (3 : I) 32 = ![0, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_27_ok

def sharpSub17_2_22 : GridTree := .split 2 32 sharpSub17_2_10 sharpSub17_2_21
theorem sharpSub17_2_22_ok : tree19 sharpRay17 (1 : ℤ) ![0, 32, 0, 0] ![32, 64, 64, 64] sharpSub17_2_22 := by
  change (![0, 32, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![32, 64, 64, 64] : IV) (2 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![0, 32, 0, 0] (Function.update ![32, 64, 64, 64] (2 : I) 32) sharpSub17_2_10 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![0, 32, 0, 0] (2 : I) 32) ![32, 64, 64, 64] sharpSub17_2_21
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 64] : IV) (2 : I) 32 = ![32, 64, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_2_10_ok
  · have eq : Function.update (![0, 32, 0, 0] : IV) (2 : I) 32 = ![0, 32, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_2_21_ok

end MathProofs.ConcaveCoverage.Box
