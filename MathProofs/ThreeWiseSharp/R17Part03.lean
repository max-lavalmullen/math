import MathProofs.ThreeWiseSharp.Ray17

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf17_26 : GridTree := .leaf (some (3 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_26_ok : tree19 sharpRay17 (1 : ℤ) ![32, 0, 0, 0] ![64, 32, 32, 32] sharpLeaf17_26 := by
  change leaf19 sharpRay17 (1 : ℤ) ![32, 0, 0, 0] ![64, 32, 32, 32] (some (3 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf17_25 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_25_ok : tree19 sharpRay17 (1 : ℤ) ![32, 0, 0, 32] ![48, 16, 32, 64] sharpLeaf17_25 := by
  change leaf19 sharpRay17 (1 : ℤ) ![32, 0, 0, 32] ![48, 16, 32, 64] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf17_24 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_24_ok : tree19 sharpRay17 (1 : ℤ) ![32, 16, 0, 32] ![48, 32, 16, 64] sharpLeaf17_24 := by
  change leaf19 sharpRay17 (1 : ℤ) ![32, 16, 0, 32] ![48, 32, 16, 64] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf17_23 : GridTree := .leaf (some (3 : M)) ![1, 1, 1, 0, 0, 1]
theorem sharpLeaf17_23_ok : tree19 sharpRay17 (1 : ℤ) ![32, 16, 16, 32] ![48, 32, 32, 64] sharpLeaf17_23 := by
  change leaf19 sharpRay17 (1 : ℤ) ![32, 16, 16, 32] ![48, 32, 32, 64] (some (3 : M)) ![1, 1, 1, 0, 0, 1]
  decide +kernel

def sharpSub17_3_4 : GridTree := .split 2 16 sharpLeaf17_24 sharpLeaf17_23
theorem sharpSub17_3_4_ok : tree19 sharpRay17 (1 : ℤ) ![32, 16, 0, 32] ![48, 32, 32, 64] sharpSub17_3_4 := by
  change (![32, 16, 0, 32] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![48, 32, 32, 64] : IV) (2 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![32, 16, 0, 32] (Function.update ![48, 32, 32, 64] (2 : I) 16) sharpLeaf17_24 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![32, 16, 0, 32] (2 : I) 16) ![48, 32, 32, 64] sharpLeaf17_23
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 32, 64] : IV) (2 : I) 16 = ![48, 32, 16, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_24_ok
  · have eq : Function.update (![32, 16, 0, 32] : IV) (2 : I) 16 = ![32, 16, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_23_ok

def sharpSub17_3_5 : GridTree := .split 1 16 sharpLeaf17_25 sharpSub17_3_4
theorem sharpSub17_3_5_ok : tree19 sharpRay17 (1 : ℤ) ![32, 0, 0, 32] ![48, 32, 32, 64] sharpSub17_3_5 := by
  change (![32, 0, 0, 32] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![48, 32, 32, 64] : IV) (1 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![32, 0, 0, 32] (Function.update ![48, 32, 32, 64] (1 : I) 16) sharpLeaf17_25 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![32, 0, 0, 32] (1 : I) 16) ![48, 32, 32, 64] sharpSub17_3_4
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 32, 64] : IV) (1 : I) 16 = ![48, 16, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_25_ok
  · have eq : Function.update (![32, 0, 0, 32] : IV) (1 : I) 16 = ![32, 16, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_3_4_ok

def sharpLeaf17_22 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_22_ok : tree19 sharpRay17 (1 : ℤ) ![48, 0, 0, 32] ![64, 16, 32, 64] sharpLeaf17_22 := by
  change leaf19 sharpRay17 (1 : ℤ) ![48, 0, 0, 32] ![64, 16, 32, 64] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf17_21 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_21_ok : tree19 sharpRay17 (1 : ℤ) ![48, 16, 0, 32] ![64, 32, 16, 64] sharpLeaf17_21 := by
  change leaf19 sharpRay17 (1 : ℤ) ![48, 16, 0, 32] ![64, 32, 16, 64] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf17_20 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 0, 0, 1]
theorem sharpLeaf17_20_ok : tree19 sharpRay17 (1 : ℤ) ![48, 16, 16, 32] ![64, 32, 32, 64] sharpLeaf17_20 := by
  change leaf19 sharpRay17 (1 : ℤ) ![48, 16, 16, 32] ![64, 32, 32, 64] (some (0 : M)) ![1, 1, 1, 0, 0, 1]
  decide +kernel

def sharpSub17_3_9 : GridTree := .split 2 16 sharpLeaf17_21 sharpLeaf17_20
theorem sharpSub17_3_9_ok : tree19 sharpRay17 (1 : ℤ) ![48, 16, 0, 32] ![64, 32, 32, 64] sharpSub17_3_9 := by
  change (![48, 16, 0, 32] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![64, 32, 32, 64] : IV) (2 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![48, 16, 0, 32] (Function.update ![64, 32, 32, 64] (2 : I) 16) sharpLeaf17_21 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![48, 16, 0, 32] (2 : I) 16) ![64, 32, 32, 64] sharpLeaf17_20
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 32, 64] : IV) (2 : I) 16 = ![64, 32, 16, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_21_ok
  · have eq : Function.update (![48, 16, 0, 32] : IV) (2 : I) 16 = ![48, 16, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_20_ok

def sharpSub17_3_10 : GridTree := .split 1 16 sharpLeaf17_22 sharpSub17_3_9
theorem sharpSub17_3_10_ok : tree19 sharpRay17 (1 : ℤ) ![48, 0, 0, 32] ![64, 32, 32, 64] sharpSub17_3_10 := by
  change (![48, 0, 0, 32] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![64, 32, 32, 64] : IV) (1 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![48, 0, 0, 32] (Function.update ![64, 32, 32, 64] (1 : I) 16) sharpLeaf17_22 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![48, 0, 0, 32] (1 : I) 16) ![64, 32, 32, 64] sharpSub17_3_9
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 32, 64] : IV) (1 : I) 16 = ![64, 16, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_22_ok
  · have eq : Function.update (![48, 0, 0, 32] : IV) (1 : I) 16 = ![48, 16, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_3_9_ok

def sharpSub17_3_11 : GridTree := .split 0 48 sharpSub17_3_5 sharpSub17_3_10
theorem sharpSub17_3_11_ok : tree19 sharpRay17 (1 : ℤ) ![32, 0, 0, 32] ![64, 32, 32, 64] sharpSub17_3_11 := by
  change (![32, 0, 0, 32] : IV) (0 : I) ≤ 48 ∧ 48 ≤ (![64, 32, 32, 64] : IV) (0 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![32, 0, 0, 32] (Function.update ![64, 32, 32, 64] (0 : I) 48) sharpSub17_3_5 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![32, 0, 0, 32] (0 : I) 48) ![64, 32, 32, 64] sharpSub17_3_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 32, 64] : IV) (0 : I) 48 = ![48, 32, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_3_5_ok
  · have eq : Function.update (![32, 0, 0, 32] : IV) (0 : I) 48 = ![48, 0, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_3_10_ok

def sharpSub17_3_12 : GridTree := .split 3 32 sharpLeaf17_26 sharpSub17_3_11
theorem sharpSub17_3_12_ok : tree19 sharpRay17 (1 : ℤ) ![32, 0, 0, 0] ![64, 32, 32, 64] sharpSub17_3_12 := by
  change (![32, 0, 0, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![64, 32, 32, 64] : IV) (3 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![32, 0, 0, 0] (Function.update ![64, 32, 32, 64] (3 : I) 32) sharpLeaf17_26 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![32, 0, 0, 0] (3 : I) 32) ![64, 32, 32, 64] sharpSub17_3_11
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 32, 64] : IV) (3 : I) 32 = ![64, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_26_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (3 : I) 32 = ![32, 0, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_3_11_ok

def sharpLeaf17_19 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_19_ok : tree19 sharpRay17 (1 : ℤ) ![32, 0, 32, 0] ![48, 16, 64, 32] sharpLeaf17_19 := by
  change leaf19 sharpRay17 (1 : ℤ) ![32, 0, 32, 0] ![48, 16, 64, 32] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf17_18 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_18_ok : tree19 sharpRay17 (1 : ℤ) ![32, 16, 32, 0] ![48, 32, 48, 32] sharpLeaf17_18 := by
  change leaf19 sharpRay17 (1 : ℤ) ![32, 16, 32, 0] ![48, 32, 48, 32] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf17_17 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 0, 0, 1]
theorem sharpLeaf17_17_ok : tree19 sharpRay17 (1 : ℤ) ![32, 16, 48, 0] ![48, 32, 64, 32] sharpLeaf17_17 := by
  change leaf19 sharpRay17 (1 : ℤ) ![32, 16, 48, 0] ![48, 32, 64, 32] (some (0 : M)) ![1, 1, 1, 0, 0, 1]
  decide +kernel

def sharpSub17_3_16 : GridTree := .split 2 48 sharpLeaf17_18 sharpLeaf17_17
theorem sharpSub17_3_16_ok : tree19 sharpRay17 (1 : ℤ) ![32, 16, 32, 0] ![48, 32, 64, 32] sharpSub17_3_16 := by
  change (![32, 16, 32, 0] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![48, 32, 64, 32] : IV) (2 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![32, 16, 32, 0] (Function.update ![48, 32, 64, 32] (2 : I) 48) sharpLeaf17_18 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![32, 16, 32, 0] (2 : I) 48) ![48, 32, 64, 32] sharpLeaf17_17
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 64, 32] : IV) (2 : I) 48 = ![48, 32, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_18_ok
  · have eq : Function.update (![32, 16, 32, 0] : IV) (2 : I) 48 = ![32, 16, 48, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_17_ok

def sharpSub17_3_17 : GridTree := .split 1 16 sharpLeaf17_19 sharpSub17_3_16
theorem sharpSub17_3_17_ok : tree19 sharpRay17 (1 : ℤ) ![32, 0, 32, 0] ![48, 32, 64, 32] sharpSub17_3_17 := by
  change (![32, 0, 32, 0] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![48, 32, 64, 32] : IV) (1 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![32, 0, 32, 0] (Function.update ![48, 32, 64, 32] (1 : I) 16) sharpLeaf17_19 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![32, 0, 32, 0] (1 : I) 16) ![48, 32, 64, 32] sharpSub17_3_16
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 64, 32] : IV) (1 : I) 16 = ![48, 16, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_19_ok
  · have eq : Function.update (![32, 0, 32, 0] : IV) (1 : I) 16 = ![32, 16, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_3_16_ok

def sharpLeaf17_16 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_16_ok : tree19 sharpRay17 (1 : ℤ) ![48, 0, 32, 0] ![64, 16, 64, 32] sharpLeaf17_16 := by
  change leaf19 sharpRay17 (1 : ℤ) ![48, 0, 32, 0] ![64, 16, 64, 32] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf17_15 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_15_ok : tree19 sharpRay17 (1 : ℤ) ![48, 16, 32, 0] ![64, 32, 48, 32] sharpLeaf17_15 := by
  change leaf19 sharpRay17 (1 : ℤ) ![48, 16, 32, 0] ![64, 32, 48, 32] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf17_14 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 0, 0, 1]
theorem sharpLeaf17_14_ok : tree19 sharpRay17 (1 : ℤ) ![48, 16, 48, 0] ![64, 32, 64, 32] sharpLeaf17_14 := by
  change leaf19 sharpRay17 (1 : ℤ) ![48, 16, 48, 0] ![64, 32, 64, 32] (some (0 : M)) ![1, 1, 1, 0, 0, 1]
  decide +kernel

def sharpSub17_3_21 : GridTree := .split 2 48 sharpLeaf17_15 sharpLeaf17_14
theorem sharpSub17_3_21_ok : tree19 sharpRay17 (1 : ℤ) ![48, 16, 32, 0] ![64, 32, 64, 32] sharpSub17_3_21 := by
  change (![48, 16, 32, 0] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![64, 32, 64, 32] : IV) (2 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![48, 16, 32, 0] (Function.update ![64, 32, 64, 32] (2 : I) 48) sharpLeaf17_15 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![48, 16, 32, 0] (2 : I) 48) ![64, 32, 64, 32] sharpLeaf17_14
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 64, 32] : IV) (2 : I) 48 = ![64, 32, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_15_ok
  · have eq : Function.update (![48, 16, 32, 0] : IV) (2 : I) 48 = ![48, 16, 48, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_14_ok

def sharpSub17_3_22 : GridTree := .split 1 16 sharpLeaf17_16 sharpSub17_3_21
theorem sharpSub17_3_22_ok : tree19 sharpRay17 (1 : ℤ) ![48, 0, 32, 0] ![64, 32, 64, 32] sharpSub17_3_22 := by
  change (![48, 0, 32, 0] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![64, 32, 64, 32] : IV) (1 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![48, 0, 32, 0] (Function.update ![64, 32, 64, 32] (1 : I) 16) sharpLeaf17_16 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![48, 0, 32, 0] (1 : I) 16) ![64, 32, 64, 32] sharpSub17_3_21
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 64, 32] : IV) (1 : I) 16 = ![64, 16, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_16_ok
  · have eq : Function.update (![48, 0, 32, 0] : IV) (1 : I) 16 = ![48, 16, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_3_21_ok

def sharpSub17_3_23 : GridTree := .split 0 48 sharpSub17_3_17 sharpSub17_3_22
theorem sharpSub17_3_23_ok : tree19 sharpRay17 (1 : ℤ) ![32, 0, 32, 0] ![64, 32, 64, 32] sharpSub17_3_23 := by
  change (![32, 0, 32, 0] : IV) (0 : I) ≤ 48 ∧ 48 ≤ (![64, 32, 64, 32] : IV) (0 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![32, 0, 32, 0] (Function.update ![64, 32, 64, 32] (0 : I) 48) sharpSub17_3_17 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![32, 0, 32, 0] (0 : I) 48) ![64, 32, 64, 32] sharpSub17_3_22
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 64, 32] : IV) (0 : I) 48 = ![48, 32, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_3_17_ok
  · have eq : Function.update (![32, 0, 32, 0] : IV) (0 : I) 48 = ![48, 0, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_3_22_ok

def sharpLeaf17_13 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 0, 0, 1]
theorem sharpLeaf17_13_ok : tree19 sharpRay17 (1 : ℤ) ![32, 0, 32, 32] ![64, 32, 64, 64] sharpLeaf17_13 := by
  change leaf19 sharpRay17 (1 : ℤ) ![32, 0, 32, 32] ![64, 32, 64, 64] (some (0 : M)) ![1, 1, 1, 0, 0, 1]
  decide +kernel

def sharpSub17_3_25 : GridTree := .split 3 32 sharpSub17_3_23 sharpLeaf17_13
theorem sharpSub17_3_25_ok : tree19 sharpRay17 (1 : ℤ) ![32, 0, 32, 0] ![64, 32, 64, 64] sharpSub17_3_25 := by
  change (![32, 0, 32, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![64, 32, 64, 64] : IV) (3 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![32, 0, 32, 0] (Function.update ![64, 32, 64, 64] (3 : I) 32) sharpSub17_3_23 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![32, 0, 32, 0] (3 : I) 32) ![64, 32, 64, 64] sharpLeaf17_13
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 64, 64] : IV) (3 : I) 32 = ![64, 32, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_3_23_ok
  · have eq : Function.update (![32, 0, 32, 0] : IV) (3 : I) 32 = ![32, 0, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_13_ok

def sharpSub17_3_26 : GridTree := .split 2 32 sharpSub17_3_12 sharpSub17_3_25
theorem sharpSub17_3_26_ok : tree19 sharpRay17 (1 : ℤ) ![32, 0, 0, 0] ![64, 32, 64, 64] sharpSub17_3_26 := by
  change (![32, 0, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![64, 32, 64, 64] : IV) (2 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![32, 0, 0, 0] (Function.update ![64, 32, 64, 64] (2 : I) 32) sharpSub17_3_12 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![32, 0, 0, 0] (2 : I) 32) ![64, 32, 64, 64] sharpSub17_3_25
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 64, 64] : IV) (2 : I) 32 = ![64, 32, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_3_12_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (2 : I) 32 = ![32, 0, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_3_25_ok

end MathProofs.ConcaveCoverage.Box
