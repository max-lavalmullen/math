import MathProofs.ThreeWiseSharp.Ray25

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf25_25 : GridTree := .leaf (some (3 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf25_25_ok : tree19 sharpRay25 (2 : ℤ) ![32, 0, 0, 0] ![64, 32, 32, 32] sharpLeaf25_25 := by
  change leaf19 sharpRay25 (2 : ℤ) ![32, 0, 0, 0] ![64, 32, 32, 32] (some (3 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf25_24 : GridTree := .leaf (some (6 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf25_24_ok : tree19 sharpRay25 (2 : ℤ) ![32, 0, 0, 32] ![48, 32, 32, 64] sharpLeaf25_24 := by
  change leaf19 sharpRay25 (2 : ℤ) ![32, 0, 0, 32] ![48, 32, 32, 64] (some (6 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf25_23 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf25_23_ok : tree19 sharpRay25 (2 : ℤ) ![48, 0, 0, 32] ![64, 16, 32, 64] sharpLeaf25_23 := by
  change leaf19 sharpRay25 (2 : ℤ) ![48, 0, 0, 32] ![64, 16, 32, 64] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf25_22 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf25_22_ok : tree19 sharpRay25 (2 : ℤ) ![48, 16, 0, 32] ![64, 32, 16, 64] sharpLeaf25_22 := by
  change leaf19 sharpRay25 (2 : ℤ) ![48, 16, 0, 32] ![64, 32, 16, 64] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf25_21 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf25_21_ok : tree19 sharpRay25 (2 : ℤ) ![48, 16, 16, 32] ![64, 32, 32, 64] sharpLeaf25_21 := by
  change leaf19 sharpRay25 (2 : ℤ) ![48, 16, 16, 32] ![64, 32, 32, 64] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub25_2_5 : GridTree := .split 2 16 sharpLeaf25_22 sharpLeaf25_21
theorem sharpSub25_2_5_ok : tree19 sharpRay25 (2 : ℤ) ![48, 16, 0, 32] ![64, 32, 32, 64] sharpSub25_2_5 := by
  change (![48, 16, 0, 32] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![64, 32, 32, 64] : IV) (2 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![48, 16, 0, 32] (Function.update ![64, 32, 32, 64] (2 : I) 16) sharpLeaf25_22 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![48, 16, 0, 32] (2 : I) 16) ![64, 32, 32, 64] sharpLeaf25_21
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 32, 64] : IV) (2 : I) 16 = ![64, 32, 16, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_22_ok
  · have eq : Function.update (![48, 16, 0, 32] : IV) (2 : I) 16 = ![48, 16, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_21_ok

def sharpSub25_2_6 : GridTree := .split 1 16 sharpLeaf25_23 sharpSub25_2_5
theorem sharpSub25_2_6_ok : tree19 sharpRay25 (2 : ℤ) ![48, 0, 0, 32] ![64, 32, 32, 64] sharpSub25_2_6 := by
  change (![48, 0, 0, 32] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![64, 32, 32, 64] : IV) (1 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![48, 0, 0, 32] (Function.update ![64, 32, 32, 64] (1 : I) 16) sharpLeaf25_23 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![48, 0, 0, 32] (1 : I) 16) ![64, 32, 32, 64] sharpSub25_2_5
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 32, 64] : IV) (1 : I) 16 = ![64, 16, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_23_ok
  · have eq : Function.update (![48, 0, 0, 32] : IV) (1 : I) 16 = ![48, 16, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_2_5_ok

def sharpSub25_2_7 : GridTree := .split 0 48 sharpLeaf25_24 sharpSub25_2_6
theorem sharpSub25_2_7_ok : tree19 sharpRay25 (2 : ℤ) ![32, 0, 0, 32] ![64, 32, 32, 64] sharpSub25_2_7 := by
  change (![32, 0, 0, 32] : IV) (0 : I) ≤ 48 ∧ 48 ≤ (![64, 32, 32, 64] : IV) (0 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![32, 0, 0, 32] (Function.update ![64, 32, 32, 64] (0 : I) 48) sharpLeaf25_24 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![32, 0, 0, 32] (0 : I) 48) ![64, 32, 32, 64] sharpSub25_2_6
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 32, 64] : IV) (0 : I) 48 = ![48, 32, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_24_ok
  · have eq : Function.update (![32, 0, 0, 32] : IV) (0 : I) 48 = ![48, 0, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_2_6_ok

def sharpSub25_2_8 : GridTree := .split 3 32 sharpLeaf25_25 sharpSub25_2_7
theorem sharpSub25_2_8_ok : tree19 sharpRay25 (2 : ℤ) ![32, 0, 0, 0] ![64, 32, 32, 64] sharpSub25_2_8 := by
  change (![32, 0, 0, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![64, 32, 32, 64] : IV) (3 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![32, 0, 0, 0] (Function.update ![64, 32, 32, 64] (3 : I) 32) sharpLeaf25_25 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![32, 0, 0, 0] (3 : I) 32) ![64, 32, 32, 64] sharpSub25_2_7
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 32, 64] : IV) (3 : I) 32 = ![64, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_25_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (3 : I) 32 = ![32, 0, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_2_7_ok

def sharpLeaf25_20 : GridTree := .leaf (some (5 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf25_20_ok : tree19 sharpRay25 (2 : ℤ) ![32, 0, 32, 0] ![48, 32, 64, 32] sharpLeaf25_20 := by
  change leaf19 sharpRay25 (2 : ℤ) ![32, 0, 32, 0] ![48, 32, 64, 32] (some (5 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf25_19 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf25_19_ok : tree19 sharpRay25 (2 : ℤ) ![48, 0, 32, 0] ![64, 16, 64, 32] sharpLeaf25_19 := by
  change leaf19 sharpRay25 (2 : ℤ) ![48, 0, 32, 0] ![64, 16, 64, 32] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf25_18 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf25_18_ok : tree19 sharpRay25 (2 : ℤ) ![48, 16, 32, 0] ![64, 32, 48, 32] sharpLeaf25_18 := by
  change leaf19 sharpRay25 (2 : ℤ) ![48, 16, 32, 0] ![64, 32, 48, 32] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf25_17 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf25_17_ok : tree19 sharpRay25 (2 : ℤ) ![48, 16, 48, 0] ![64, 32, 64, 32] sharpLeaf25_17 := by
  change leaf19 sharpRay25 (2 : ℤ) ![48, 16, 48, 0] ![64, 32, 64, 32] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub25_2_13 : GridTree := .split 2 48 sharpLeaf25_18 sharpLeaf25_17
theorem sharpSub25_2_13_ok : tree19 sharpRay25 (2 : ℤ) ![48, 16, 32, 0] ![64, 32, 64, 32] sharpSub25_2_13 := by
  change (![48, 16, 32, 0] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![64, 32, 64, 32] : IV) (2 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![48, 16, 32, 0] (Function.update ![64, 32, 64, 32] (2 : I) 48) sharpLeaf25_18 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![48, 16, 32, 0] (2 : I) 48) ![64, 32, 64, 32] sharpLeaf25_17
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 64, 32] : IV) (2 : I) 48 = ![64, 32, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_18_ok
  · have eq : Function.update (![48, 16, 32, 0] : IV) (2 : I) 48 = ![48, 16, 48, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_17_ok

def sharpSub25_2_14 : GridTree := .split 1 16 sharpLeaf25_19 sharpSub25_2_13
theorem sharpSub25_2_14_ok : tree19 sharpRay25 (2 : ℤ) ![48, 0, 32, 0] ![64, 32, 64, 32] sharpSub25_2_14 := by
  change (![48, 0, 32, 0] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![64, 32, 64, 32] : IV) (1 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![48, 0, 32, 0] (Function.update ![64, 32, 64, 32] (1 : I) 16) sharpLeaf25_19 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![48, 0, 32, 0] (1 : I) 16) ![64, 32, 64, 32] sharpSub25_2_13
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 64, 32] : IV) (1 : I) 16 = ![64, 16, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_19_ok
  · have eq : Function.update (![48, 0, 32, 0] : IV) (1 : I) 16 = ![48, 16, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_2_13_ok

def sharpSub25_2_15 : GridTree := .split 0 48 sharpLeaf25_20 sharpSub25_2_14
theorem sharpSub25_2_15_ok : tree19 sharpRay25 (2 : ℤ) ![32, 0, 32, 0] ![64, 32, 64, 32] sharpSub25_2_15 := by
  change (![32, 0, 32, 0] : IV) (0 : I) ≤ 48 ∧ 48 ≤ (![64, 32, 64, 32] : IV) (0 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![32, 0, 32, 0] (Function.update ![64, 32, 64, 32] (0 : I) 48) sharpLeaf25_20 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![32, 0, 32, 0] (0 : I) 48) ![64, 32, 64, 32] sharpSub25_2_14
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 64, 32] : IV) (0 : I) 48 = ![48, 32, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_20_ok
  · have eq : Function.update (![32, 0, 32, 0] : IV) (0 : I) 48 = ![48, 0, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_2_14_ok

def sharpLeaf25_16 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf25_16_ok : tree19 sharpRay25 (2 : ℤ) ![32, 0, 32, 32] ![48, 16, 48, 64] sharpLeaf25_16 := by
  change leaf19 sharpRay25 (2 : ℤ) ![32, 0, 32, 32] ![48, 16, 48, 64] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf25_15 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf25_15_ok : tree19 sharpRay25 (2 : ℤ) ![32, 0, 48, 32] ![48, 16, 64, 64] sharpLeaf25_15 := by
  change leaf19 sharpRay25 (2 : ℤ) ![32, 0, 48, 32] ![48, 16, 64, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub25_2_18 : GridTree := .split 2 48 sharpLeaf25_16 sharpLeaf25_15
theorem sharpSub25_2_18_ok : tree19 sharpRay25 (2 : ℤ) ![32, 0, 32, 32] ![48, 16, 64, 64] sharpSub25_2_18 := by
  change (![32, 0, 32, 32] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![48, 16, 64, 64] : IV) (2 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![32, 0, 32, 32] (Function.update ![48, 16, 64, 64] (2 : I) 48) sharpLeaf25_16 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![32, 0, 32, 32] (2 : I) 48) ![48, 16, 64, 64] sharpLeaf25_15
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 16, 64, 64] : IV) (2 : I) 48 = ![48, 16, 48, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_16_ok
  · have eq : Function.update (![32, 0, 32, 32] : IV) (2 : I) 48 = ![32, 0, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_15_ok

def sharpLeaf25_14 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf25_14_ok : tree19 sharpRay25 (2 : ℤ) ![32, 16, 32, 32] ![48, 32, 64, 64] sharpLeaf25_14 := by
  change leaf19 sharpRay25 (2 : ℤ) ![32, 16, 32, 32] ![48, 32, 64, 64] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub25_2_20 : GridTree := .split 1 16 sharpSub25_2_18 sharpLeaf25_14
theorem sharpSub25_2_20_ok : tree19 sharpRay25 (2 : ℤ) ![32, 0, 32, 32] ![48, 32, 64, 64] sharpSub25_2_20 := by
  change (![32, 0, 32, 32] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![48, 32, 64, 64] : IV) (1 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![32, 0, 32, 32] (Function.update ![48, 32, 64, 64] (1 : I) 16) sharpSub25_2_18 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![32, 0, 32, 32] (1 : I) 16) ![48, 32, 64, 64] sharpLeaf25_14
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 64, 64] : IV) (1 : I) 16 = ![48, 16, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_2_18_ok
  · have eq : Function.update (![32, 0, 32, 32] : IV) (1 : I) 16 = ![32, 16, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_14_ok

def sharpLeaf25_13 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf25_13_ok : tree19 sharpRay25 (2 : ℤ) ![48, 0, 32, 32] ![64, 32, 64, 64] sharpLeaf25_13 := by
  change leaf19 sharpRay25 (2 : ℤ) ![48, 0, 32, 32] ![64, 32, 64, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub25_2_22 : GridTree := .split 0 48 sharpSub25_2_20 sharpLeaf25_13
theorem sharpSub25_2_22_ok : tree19 sharpRay25 (2 : ℤ) ![32, 0, 32, 32] ![64, 32, 64, 64] sharpSub25_2_22 := by
  change (![32, 0, 32, 32] : IV) (0 : I) ≤ 48 ∧ 48 ≤ (![64, 32, 64, 64] : IV) (0 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![32, 0, 32, 32] (Function.update ![64, 32, 64, 64] (0 : I) 48) sharpSub25_2_20 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![32, 0, 32, 32] (0 : I) 48) ![64, 32, 64, 64] sharpLeaf25_13
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 64, 64] : IV) (0 : I) 48 = ![48, 32, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_2_20_ok
  · have eq : Function.update (![32, 0, 32, 32] : IV) (0 : I) 48 = ![48, 0, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_13_ok

def sharpSub25_2_23 : GridTree := .split 3 32 sharpSub25_2_15 sharpSub25_2_22
theorem sharpSub25_2_23_ok : tree19 sharpRay25 (2 : ℤ) ![32, 0, 32, 0] ![64, 32, 64, 64] sharpSub25_2_23 := by
  change (![32, 0, 32, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![64, 32, 64, 64] : IV) (3 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![32, 0, 32, 0] (Function.update ![64, 32, 64, 64] (3 : I) 32) sharpSub25_2_15 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![32, 0, 32, 0] (3 : I) 32) ![64, 32, 64, 64] sharpSub25_2_22
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 64, 64] : IV) (3 : I) 32 = ![64, 32, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_2_15_ok
  · have eq : Function.update (![32, 0, 32, 0] : IV) (3 : I) 32 = ![32, 0, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_2_22_ok

def sharpSub25_2_24 : GridTree := .split 2 32 sharpSub25_2_8 sharpSub25_2_23
theorem sharpSub25_2_24_ok : tree19 sharpRay25 (2 : ℤ) ![32, 0, 0, 0] ![64, 32, 64, 64] sharpSub25_2_24 := by
  change (![32, 0, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![64, 32, 64, 64] : IV) (2 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![32, 0, 0, 0] (Function.update ![64, 32, 64, 64] (2 : I) 32) sharpSub25_2_8 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![32, 0, 0, 0] (2 : I) 32) ![64, 32, 64, 64] sharpSub25_2_23
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 64, 64] : IV) (2 : I) 32 = ![64, 32, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_2_8_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (2 : I) 32 = ![32, 0, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_2_23_ok

end MathProofs.ConcaveCoverage.Box
