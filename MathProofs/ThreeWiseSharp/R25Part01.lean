import MathProofs.ThreeWiseSharp.Ray25

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf25_38 : GridTree := .leaf (some (3 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf25_38_ok : tree19 sharpRay25 (2 : ℤ) ![0, 32, 0, 0] ![32, 64, 32, 32] sharpLeaf25_38 := by
  change leaf19 sharpRay25 (2 : ℤ) ![0, 32, 0, 0] ![32, 64, 32, 32] (some (3 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf25_37 : GridTree := .leaf (some (9 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf25_37_ok : tree19 sharpRay25 (2 : ℤ) ![0, 32, 0, 32] ![16, 64, 32, 64] sharpLeaf25_37 := by
  change leaf19 sharpRay25 (2 : ℤ) ![0, 32, 0, 32] ![16, 64, 32, 64] (some (9 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf25_36 : GridTree := .leaf (some (10 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf25_36_ok : tree19 sharpRay25 (2 : ℤ) ![16, 32, 0, 32] ![32, 48, 32, 64] sharpLeaf25_36 := by
  change leaf19 sharpRay25 (2 : ℤ) ![16, 32, 0, 32] ![32, 48, 32, 64] (some (10 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf25_35 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf25_35_ok : tree19 sharpRay25 (2 : ℤ) ![16, 48, 0, 32] ![32, 64, 16, 64] sharpLeaf25_35 := by
  change leaf19 sharpRay25 (2 : ℤ) ![16, 48, 0, 32] ![32, 64, 16, 64] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf25_34 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf25_34_ok : tree19 sharpRay25 (2 : ℤ) ![16, 48, 16, 32] ![32, 64, 32, 64] sharpLeaf25_34 := by
  change leaf19 sharpRay25 (2 : ℤ) ![16, 48, 16, 32] ![32, 64, 32, 64] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub25_1_5 : GridTree := .split 2 16 sharpLeaf25_35 sharpLeaf25_34
theorem sharpSub25_1_5_ok : tree19 sharpRay25 (2 : ℤ) ![16, 48, 0, 32] ![32, 64, 32, 64] sharpSub25_1_5 := by
  change (![16, 48, 0, 32] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![32, 64, 32, 64] : IV) (2 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![16, 48, 0, 32] (Function.update ![32, 64, 32, 64] (2 : I) 16) sharpLeaf25_35 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![16, 48, 0, 32] (2 : I) 16) ![32, 64, 32, 64] sharpLeaf25_34
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 32, 64] : IV) (2 : I) 16 = ![32, 64, 16, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_35_ok
  · have eq : Function.update (![16, 48, 0, 32] : IV) (2 : I) 16 = ![16, 48, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_34_ok

def sharpSub25_1_6 : GridTree := .split 1 48 sharpLeaf25_36 sharpSub25_1_5
theorem sharpSub25_1_6_ok : tree19 sharpRay25 (2 : ℤ) ![16, 32, 0, 32] ![32, 64, 32, 64] sharpSub25_1_6 := by
  change (![16, 32, 0, 32] : IV) (1 : I) ≤ 48 ∧ 48 ≤ (![32, 64, 32, 64] : IV) (1 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![16, 32, 0, 32] (Function.update ![32, 64, 32, 64] (1 : I) 48) sharpLeaf25_36 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![16, 32, 0, 32] (1 : I) 48) ![32, 64, 32, 64] sharpSub25_1_5
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 32, 64] : IV) (1 : I) 48 = ![32, 48, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_36_ok
  · have eq : Function.update (![16, 32, 0, 32] : IV) (1 : I) 48 = ![16, 48, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_1_5_ok

def sharpSub25_1_7 : GridTree := .split 0 16 sharpLeaf25_37 sharpSub25_1_6
theorem sharpSub25_1_7_ok : tree19 sharpRay25 (2 : ℤ) ![0, 32, 0, 32] ![32, 64, 32, 64] sharpSub25_1_7 := by
  change (![0, 32, 0, 32] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 64, 32, 64] : IV) (0 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![0, 32, 0, 32] (Function.update ![32, 64, 32, 64] (0 : I) 16) sharpLeaf25_37 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![0, 32, 0, 32] (0 : I) 16) ![32, 64, 32, 64] sharpSub25_1_6
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 32, 64] : IV) (0 : I) 16 = ![16, 64, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_37_ok
  · have eq : Function.update (![0, 32, 0, 32] : IV) (0 : I) 16 = ![16, 32, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_1_6_ok

def sharpSub25_1_8 : GridTree := .split 3 32 sharpLeaf25_38 sharpSub25_1_7
theorem sharpSub25_1_8_ok : tree19 sharpRay25 (2 : ℤ) ![0, 32, 0, 0] ![32, 64, 32, 64] sharpSub25_1_8 := by
  change (![0, 32, 0, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![32, 64, 32, 64] : IV) (3 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![0, 32, 0, 0] (Function.update ![32, 64, 32, 64] (3 : I) 32) sharpLeaf25_38 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![0, 32, 0, 0] (3 : I) 32) ![32, 64, 32, 64] sharpSub25_1_7
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 32, 64] : IV) (3 : I) 32 = ![32, 64, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_38_ok
  · have eq : Function.update (![0, 32, 0, 0] : IV) (3 : I) 32 = ![0, 32, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_1_7_ok

def sharpLeaf25_33 : GridTree := .leaf (some (9 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf25_33_ok : tree19 sharpRay25 (2 : ℤ) ![0, 32, 32, 0] ![16, 64, 64, 32] sharpLeaf25_33 := by
  change leaf19 sharpRay25 (2 : ℤ) ![0, 32, 32, 0] ![16, 64, 64, 32] (some (9 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf25_32 : GridTree := .leaf (some (9 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf25_32_ok : tree19 sharpRay25 (2 : ℤ) ![16, 32, 32, 0] ![32, 48, 64, 32] sharpLeaf25_32 := by
  change leaf19 sharpRay25 (2 : ℤ) ![16, 32, 32, 0] ![32, 48, 64, 32] (some (9 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf25_31 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf25_31_ok : tree19 sharpRay25 (2 : ℤ) ![16, 48, 32, 0] ![32, 64, 48, 32] sharpLeaf25_31 := by
  change leaf19 sharpRay25 (2 : ℤ) ![16, 48, 32, 0] ![32, 64, 48, 32] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf25_30 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf25_30_ok : tree19 sharpRay25 (2 : ℤ) ![16, 48, 48, 0] ![32, 64, 64, 32] sharpLeaf25_30 := by
  change leaf19 sharpRay25 (2 : ℤ) ![16, 48, 48, 0] ![32, 64, 64, 32] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub25_1_13 : GridTree := .split 2 48 sharpLeaf25_31 sharpLeaf25_30
theorem sharpSub25_1_13_ok : tree19 sharpRay25 (2 : ℤ) ![16, 48, 32, 0] ![32, 64, 64, 32] sharpSub25_1_13 := by
  change (![16, 48, 32, 0] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![32, 64, 64, 32] : IV) (2 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![16, 48, 32, 0] (Function.update ![32, 64, 64, 32] (2 : I) 48) sharpLeaf25_31 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![16, 48, 32, 0] (2 : I) 48) ![32, 64, 64, 32] sharpLeaf25_30
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 32] : IV) (2 : I) 48 = ![32, 64, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_31_ok
  · have eq : Function.update (![16, 48, 32, 0] : IV) (2 : I) 48 = ![16, 48, 48, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_30_ok

def sharpSub25_1_14 : GridTree := .split 1 48 sharpLeaf25_32 sharpSub25_1_13
theorem sharpSub25_1_14_ok : tree19 sharpRay25 (2 : ℤ) ![16, 32, 32, 0] ![32, 64, 64, 32] sharpSub25_1_14 := by
  change (![16, 32, 32, 0] : IV) (1 : I) ≤ 48 ∧ 48 ≤ (![32, 64, 64, 32] : IV) (1 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![16, 32, 32, 0] (Function.update ![32, 64, 64, 32] (1 : I) 48) sharpLeaf25_32 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![16, 32, 32, 0] (1 : I) 48) ![32, 64, 64, 32] sharpSub25_1_13
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 32] : IV) (1 : I) 48 = ![32, 48, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_32_ok
  · have eq : Function.update (![16, 32, 32, 0] : IV) (1 : I) 48 = ![16, 48, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_1_13_ok

def sharpSub25_1_15 : GridTree := .split 0 16 sharpLeaf25_33 sharpSub25_1_14
theorem sharpSub25_1_15_ok : tree19 sharpRay25 (2 : ℤ) ![0, 32, 32, 0] ![32, 64, 64, 32] sharpSub25_1_15 := by
  change (![0, 32, 32, 0] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 64, 64, 32] : IV) (0 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![0, 32, 32, 0] (Function.update ![32, 64, 64, 32] (0 : I) 16) sharpLeaf25_33 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![0, 32, 32, 0] (0 : I) 16) ![32, 64, 64, 32] sharpSub25_1_14
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 32] : IV) (0 : I) 16 = ![16, 64, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_33_ok
  · have eq : Function.update (![0, 32, 32, 0] : IV) (0 : I) 16 = ![16, 32, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_1_14_ok

def sharpLeaf25_29 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf25_29_ok : tree19 sharpRay25 (2 : ℤ) ![0, 32, 32, 32] ![16, 48, 48, 64] sharpLeaf25_29 := by
  change leaf19 sharpRay25 (2 : ℤ) ![0, 32, 32, 32] ![16, 48, 48, 64] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf25_28 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf25_28_ok : tree19 sharpRay25 (2 : ℤ) ![0, 32, 48, 32] ![16, 48, 64, 64] sharpLeaf25_28 := by
  change leaf19 sharpRay25 (2 : ℤ) ![0, 32, 48, 32] ![16, 48, 64, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub25_1_18 : GridTree := .split 2 48 sharpLeaf25_29 sharpLeaf25_28
theorem sharpSub25_1_18_ok : tree19 sharpRay25 (2 : ℤ) ![0, 32, 32, 32] ![16, 48, 64, 64] sharpSub25_1_18 := by
  change (![0, 32, 32, 32] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![16, 48, 64, 64] : IV) (2 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![0, 32, 32, 32] (Function.update ![16, 48, 64, 64] (2 : I) 48) sharpLeaf25_29 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![0, 32, 32, 32] (2 : I) 48) ![16, 48, 64, 64] sharpLeaf25_28
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 48, 64, 64] : IV) (2 : I) 48 = ![16, 48, 48, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_29_ok
  · have eq : Function.update (![0, 32, 32, 32] : IV) (2 : I) 48 = ![0, 32, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_28_ok

def sharpLeaf25_27 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf25_27_ok : tree19 sharpRay25 (2 : ℤ) ![0, 48, 32, 32] ![16, 64, 64, 64] sharpLeaf25_27 := by
  change leaf19 sharpRay25 (2 : ℤ) ![0, 48, 32, 32] ![16, 64, 64, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub25_1_20 : GridTree := .split 1 48 sharpSub25_1_18 sharpLeaf25_27
theorem sharpSub25_1_20_ok : tree19 sharpRay25 (2 : ℤ) ![0, 32, 32, 32] ![16, 64, 64, 64] sharpSub25_1_20 := by
  change (![0, 32, 32, 32] : IV) (1 : I) ≤ 48 ∧ 48 ≤ (![16, 64, 64, 64] : IV) (1 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![0, 32, 32, 32] (Function.update ![16, 64, 64, 64] (1 : I) 48) sharpSub25_1_18 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![0, 32, 32, 32] (1 : I) 48) ![16, 64, 64, 64] sharpLeaf25_27
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 64, 64, 64] : IV) (1 : I) 48 = ![16, 48, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_1_18_ok
  · have eq : Function.update (![0, 32, 32, 32] : IV) (1 : I) 48 = ![0, 48, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_27_ok

def sharpLeaf25_26 : GridTree := .leaf (some (9 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf25_26_ok : tree19 sharpRay25 (2 : ℤ) ![16, 32, 32, 32] ![32, 64, 64, 64] sharpLeaf25_26 := by
  change leaf19 sharpRay25 (2 : ℤ) ![16, 32, 32, 32] ![32, 64, 64, 64] (some (9 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub25_1_22 : GridTree := .split 0 16 sharpSub25_1_20 sharpLeaf25_26
theorem sharpSub25_1_22_ok : tree19 sharpRay25 (2 : ℤ) ![0, 32, 32, 32] ![32, 64, 64, 64] sharpSub25_1_22 := by
  change (![0, 32, 32, 32] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 64, 64, 64] : IV) (0 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![0, 32, 32, 32] (Function.update ![32, 64, 64, 64] (0 : I) 16) sharpSub25_1_20 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![0, 32, 32, 32] (0 : I) 16) ![32, 64, 64, 64] sharpLeaf25_26
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 64] : IV) (0 : I) 16 = ![16, 64, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_1_20_ok
  · have eq : Function.update (![0, 32, 32, 32] : IV) (0 : I) 16 = ![16, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_26_ok

def sharpSub25_1_23 : GridTree := .split 3 32 sharpSub25_1_15 sharpSub25_1_22
theorem sharpSub25_1_23_ok : tree19 sharpRay25 (2 : ℤ) ![0, 32, 32, 0] ![32, 64, 64, 64] sharpSub25_1_23 := by
  change (![0, 32, 32, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![32, 64, 64, 64] : IV) (3 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![0, 32, 32, 0] (Function.update ![32, 64, 64, 64] (3 : I) 32) sharpSub25_1_15 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![0, 32, 32, 0] (3 : I) 32) ![32, 64, 64, 64] sharpSub25_1_22
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 64] : IV) (3 : I) 32 = ![32, 64, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_1_15_ok
  · have eq : Function.update (![0, 32, 32, 0] : IV) (3 : I) 32 = ![0, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_1_22_ok

def sharpSub25_1_24 : GridTree := .split 2 32 sharpSub25_1_8 sharpSub25_1_23
theorem sharpSub25_1_24_ok : tree19 sharpRay25 (2 : ℤ) ![0, 32, 0, 0] ![32, 64, 64, 64] sharpSub25_1_24 := by
  change (![0, 32, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![32, 64, 64, 64] : IV) (2 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![0, 32, 0, 0] (Function.update ![32, 64, 64, 64] (2 : I) 32) sharpSub25_1_8 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![0, 32, 0, 0] (2 : I) 32) ![32, 64, 64, 64] sharpSub25_1_23
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 64] : IV) (2 : I) 32 = ![32, 64, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_1_8_ok
  · have eq : Function.update (![0, 32, 0, 0] : IV) (2 : I) 32 = ![0, 32, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_1_23_ok

end MathProofs.ConcaveCoverage.Box
