import MathProofs.ThreeWiseSharp.Ray17

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf17_12 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_12_ok : tree19 sharpRay17 (1 : ℤ) ![32, 32, 0, 0] ![48, 64, 32, 32] sharpLeaf17_12 := by
  change leaf19 sharpRay17 (1 : ℤ) ![32, 32, 0, 0] ![48, 64, 32, 32] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf17_11 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_11_ok : tree19 sharpRay17 (1 : ℤ) ![48, 32, 0, 0] ![64, 48, 32, 32] sharpLeaf17_11 := by
  change leaf19 sharpRay17 (1 : ℤ) ![48, 32, 0, 0] ![64, 48, 32, 32] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf17_10 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf17_10_ok : tree19 sharpRay17 (1 : ℤ) ![48, 48, 0, 0] ![64, 64, 32, 32] sharpLeaf17_10 := by
  change leaf19 sharpRay17 (1 : ℤ) ![48, 48, 0, 0] ![64, 64, 32, 32] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub17_4_3 : GridTree := .split 1 48 sharpLeaf17_11 sharpLeaf17_10
theorem sharpSub17_4_3_ok : tree19 sharpRay17 (1 : ℤ) ![48, 32, 0, 0] ![64, 64, 32, 32] sharpSub17_4_3 := by
  change (![48, 32, 0, 0] : IV) (1 : I) ≤ 48 ∧ 48 ≤ (![64, 64, 32, 32] : IV) (1 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![48, 32, 0, 0] (Function.update ![64, 64, 32, 32] (1 : I) 48) sharpLeaf17_11 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![48, 32, 0, 0] (1 : I) 48) ![64, 64, 32, 32] sharpLeaf17_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 32, 32] : IV) (1 : I) 48 = ![64, 48, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_11_ok
  · have eq : Function.update (![48, 32, 0, 0] : IV) (1 : I) 48 = ![48, 48, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_10_ok

def sharpSub17_4_4 : GridTree := .split 0 48 sharpLeaf17_12 sharpSub17_4_3
theorem sharpSub17_4_4_ok : tree19 sharpRay17 (1 : ℤ) ![32, 32, 0, 0] ![64, 64, 32, 32] sharpSub17_4_4 := by
  change (![32, 32, 0, 0] : IV) (0 : I) ≤ 48 ∧ 48 ≤ (![64, 64, 32, 32] : IV) (0 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![32, 32, 0, 0] (Function.update ![64, 64, 32, 32] (0 : I) 48) sharpLeaf17_12 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![32, 32, 0, 0] (0 : I) 48) ![64, 64, 32, 32] sharpSub17_4_3
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 32, 32] : IV) (0 : I) 48 = ![48, 64, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_12_ok
  · have eq : Function.update (![32, 32, 0, 0] : IV) (0 : I) 48 = ![48, 32, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_4_3_ok

def sharpLeaf17_9 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_9_ok : tree19 sharpRay17 (1 : ℤ) ![32, 32, 0, 32] ![48, 48, 16, 64] sharpLeaf17_9 := by
  change leaf19 sharpRay17 (1 : ℤ) ![32, 32, 0, 32] ![48, 48, 16, 64] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf17_8 : GridTree := .leaf (some (3 : M)) ![1, 1, 1, 0, 0, 1]
theorem sharpLeaf17_8_ok : tree19 sharpRay17 (1 : ℤ) ![32, 32, 16, 32] ![48, 48, 32, 64] sharpLeaf17_8 := by
  change leaf19 sharpRay17 (1 : ℤ) ![32, 32, 16, 32] ![48, 48, 32, 64] (some (3 : M)) ![1, 1, 1, 0, 0, 1]
  decide +kernel

def sharpSub17_4_7 : GridTree := .split 2 16 sharpLeaf17_9 sharpLeaf17_8
theorem sharpSub17_4_7_ok : tree19 sharpRay17 (1 : ℤ) ![32, 32, 0, 32] ![48, 48, 32, 64] sharpSub17_4_7 := by
  change (![32, 32, 0, 32] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![48, 48, 32, 64] : IV) (2 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![32, 32, 0, 32] (Function.update ![48, 48, 32, 64] (2 : I) 16) sharpLeaf17_9 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![32, 32, 0, 32] (2 : I) 16) ![48, 48, 32, 64] sharpLeaf17_8
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 48, 32, 64] : IV) (2 : I) 16 = ![48, 48, 16, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_9_ok
  · have eq : Function.update (![32, 32, 0, 32] : IV) (2 : I) 16 = ![32, 32, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_8_ok

def sharpLeaf17_7 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf17_7_ok : tree19 sharpRay17 (1 : ℤ) ![32, 48, 0, 32] ![48, 64, 32, 64] sharpLeaf17_7 := by
  change leaf19 sharpRay17 (1 : ℤ) ![32, 48, 0, 32] ![48, 64, 32, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub17_4_9 : GridTree := .split 1 48 sharpSub17_4_7 sharpLeaf17_7
theorem sharpSub17_4_9_ok : tree19 sharpRay17 (1 : ℤ) ![32, 32, 0, 32] ![48, 64, 32, 64] sharpSub17_4_9 := by
  change (![32, 32, 0, 32] : IV) (1 : I) ≤ 48 ∧ 48 ≤ (![48, 64, 32, 64] : IV) (1 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![32, 32, 0, 32] (Function.update ![48, 64, 32, 64] (1 : I) 48) sharpSub17_4_7 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![32, 32, 0, 32] (1 : I) 48) ![48, 64, 32, 64] sharpLeaf17_7
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 64, 32, 64] : IV) (1 : I) 48 = ![48, 48, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_4_7_ok
  · have eq : Function.update (![32, 32, 0, 32] : IV) (1 : I) 48 = ![32, 48, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_7_ok

def sharpLeaf17_6 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf17_6_ok : tree19 sharpRay17 (1 : ℤ) ![48, 32, 0, 32] ![64, 64, 32, 64] sharpLeaf17_6 := by
  change leaf19 sharpRay17 (1 : ℤ) ![48, 32, 0, 32] ![64, 64, 32, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub17_4_11 : GridTree := .split 0 48 sharpSub17_4_9 sharpLeaf17_6
theorem sharpSub17_4_11_ok : tree19 sharpRay17 (1 : ℤ) ![32, 32, 0, 32] ![64, 64, 32, 64] sharpSub17_4_11 := by
  change (![32, 32, 0, 32] : IV) (0 : I) ≤ 48 ∧ 48 ≤ (![64, 64, 32, 64] : IV) (0 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![32, 32, 0, 32] (Function.update ![64, 64, 32, 64] (0 : I) 48) sharpSub17_4_9 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![32, 32, 0, 32] (0 : I) 48) ![64, 64, 32, 64] sharpLeaf17_6
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 32, 64] : IV) (0 : I) 48 = ![48, 64, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_4_9_ok
  · have eq : Function.update (![32, 32, 0, 32] : IV) (0 : I) 48 = ![48, 32, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_6_ok

def sharpSub17_4_12 : GridTree := .split 3 32 sharpSub17_4_4 sharpSub17_4_11
theorem sharpSub17_4_12_ok : tree19 sharpRay17 (1 : ℤ) ![32, 32, 0, 0] ![64, 64, 32, 64] sharpSub17_4_12 := by
  change (![32, 32, 0, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 32, 64] : IV) (3 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![32, 32, 0, 0] (Function.update ![64, 64, 32, 64] (3 : I) 32) sharpSub17_4_4 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![32, 32, 0, 0] (3 : I) 32) ![64, 64, 32, 64] sharpSub17_4_11
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 32, 64] : IV) (3 : I) 32 = ![64, 64, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_4_4_ok
  · have eq : Function.update (![32, 32, 0, 0] : IV) (3 : I) 32 = ![32, 32, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_4_11_ok

def sharpLeaf17_5 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf17_5_ok : tree19 sharpRay17 (1 : ℤ) ![32, 32, 32, 0] ![48, 48, 48, 16] sharpLeaf17_5 := by
  change leaf19 sharpRay17 (1 : ℤ) ![32, 32, 32, 0] ![48, 48, 48, 16] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf17_4 : GridTree := .leaf (some (3 : M)) ![1, 1, 1, 0, 0, 1]
theorem sharpLeaf17_4_ok : tree19 sharpRay17 (1 : ℤ) ![32, 32, 32, 16] ![48, 48, 48, 32] sharpLeaf17_4 := by
  change leaf19 sharpRay17 (1 : ℤ) ![32, 32, 32, 16] ![48, 48, 48, 32] (some (3 : M)) ![1, 1, 1, 0, 0, 1]
  decide +kernel

def sharpSub17_4_15 : GridTree := .split 3 16 sharpLeaf17_5 sharpLeaf17_4
theorem sharpSub17_4_15_ok : tree19 sharpRay17 (1 : ℤ) ![32, 32, 32, 0] ![48, 48, 48, 32] sharpSub17_4_15 := by
  change (![32, 32, 32, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![48, 48, 48, 32] : IV) (3 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![32, 32, 32, 0] (Function.update ![48, 48, 48, 32] (3 : I) 16) sharpLeaf17_5 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![32, 32, 32, 0] (3 : I) 16) ![48, 48, 48, 32] sharpLeaf17_4
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 48, 48, 32] : IV) (3 : I) 16 = ![48, 48, 48, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_5_ok
  · have eq : Function.update (![32, 32, 32, 0] : IV) (3 : I) 16 = ![32, 32, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_4_ok

def sharpLeaf17_3 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 0, 0, 1]
theorem sharpLeaf17_3_ok : tree19 sharpRay17 (1 : ℤ) ![32, 32, 48, 0] ![48, 48, 64, 32] sharpLeaf17_3 := by
  change leaf19 sharpRay17 (1 : ℤ) ![32, 32, 48, 0] ![48, 48, 64, 32] (some (0 : M)) ![1, 1, 1, 0, 0, 1]
  decide +kernel

def sharpSub17_4_17 : GridTree := .split 2 48 sharpSub17_4_15 sharpLeaf17_3
theorem sharpSub17_4_17_ok : tree19 sharpRay17 (1 : ℤ) ![32, 32, 32, 0] ![48, 48, 64, 32] sharpSub17_4_17 := by
  change (![32, 32, 32, 0] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![48, 48, 64, 32] : IV) (2 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![32, 32, 32, 0] (Function.update ![48, 48, 64, 32] (2 : I) 48) sharpSub17_4_15 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![32, 32, 32, 0] (2 : I) 48) ![48, 48, 64, 32] sharpLeaf17_3
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 48, 64, 32] : IV) (2 : I) 48 = ![48, 48, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_4_15_ok
  · have eq : Function.update (![32, 32, 32, 0] : IV) (2 : I) 48 = ![32, 32, 48, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_3_ok

def sharpLeaf17_2 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf17_2_ok : tree19 sharpRay17 (1 : ℤ) ![32, 48, 32, 0] ![48, 64, 64, 32] sharpLeaf17_2 := by
  change leaf19 sharpRay17 (1 : ℤ) ![32, 48, 32, 0] ![48, 64, 64, 32] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub17_4_19 : GridTree := .split 1 48 sharpSub17_4_17 sharpLeaf17_2
theorem sharpSub17_4_19_ok : tree19 sharpRay17 (1 : ℤ) ![32, 32, 32, 0] ![48, 64, 64, 32] sharpSub17_4_19 := by
  change (![32, 32, 32, 0] : IV) (1 : I) ≤ 48 ∧ 48 ≤ (![48, 64, 64, 32] : IV) (1 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![32, 32, 32, 0] (Function.update ![48, 64, 64, 32] (1 : I) 48) sharpSub17_4_17 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![32, 32, 32, 0] (1 : I) 48) ![48, 64, 64, 32] sharpLeaf17_2
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 64, 64, 32] : IV) (1 : I) 48 = ![48, 48, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_4_17_ok
  · have eq : Function.update (![32, 32, 32, 0] : IV) (1 : I) 48 = ![32, 48, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_2_ok

def sharpLeaf17_1 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf17_1_ok : tree19 sharpRay17 (1 : ℤ) ![48, 32, 32, 0] ![64, 64, 64, 32] sharpLeaf17_1 := by
  change leaf19 sharpRay17 (1 : ℤ) ![48, 32, 32, 0] ![64, 64, 64, 32] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub17_4_21 : GridTree := .split 0 48 sharpSub17_4_19 sharpLeaf17_1
theorem sharpSub17_4_21_ok : tree19 sharpRay17 (1 : ℤ) ![32, 32, 32, 0] ![64, 64, 64, 32] sharpSub17_4_21 := by
  change (![32, 32, 32, 0] : IV) (0 : I) ≤ 48 ∧ 48 ≤ (![64, 64, 64, 32] : IV) (0 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![32, 32, 32, 0] (Function.update ![64, 64, 64, 32] (0 : I) 48) sharpSub17_4_19 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![32, 32, 32, 0] (0 : I) 48) ![64, 64, 64, 32] sharpLeaf17_1
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 32] : IV) (0 : I) 48 = ![48, 64, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_4_19_ok
  · have eq : Function.update (![32, 32, 32, 0] : IV) (0 : I) 48 = ![48, 32, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_1_ok

def sharpLeaf17_0 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf17_0_ok : tree19 sharpRay17 (1 : ℤ) ![32, 32, 32, 32] ![64, 64, 64, 64] sharpLeaf17_0 := by
  change leaf19 sharpRay17 (1 : ℤ) ![32, 32, 32, 32] ![64, 64, 64, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub17_4_23 : GridTree := .split 3 32 sharpSub17_4_21 sharpLeaf17_0
theorem sharpSub17_4_23_ok : tree19 sharpRay17 (1 : ℤ) ![32, 32, 32, 0] ![64, 64, 64, 64] sharpSub17_4_23 := by
  change (![32, 32, 32, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (3 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![32, 32, 32, 0] (Function.update ![64, 64, 64, 64] (3 : I) 32) sharpSub17_4_21 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![32, 32, 32, 0] (3 : I) 32) ![64, 64, 64, 64] sharpLeaf17_0
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (3 : I) 32 = ![64, 64, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_4_21_ok
  · have eq : Function.update (![32, 32, 32, 0] : IV) (3 : I) 32 = ![32, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf17_0_ok

def sharpSub17_4_24 : GridTree := .split 2 32 sharpSub17_4_12 sharpSub17_4_23
theorem sharpSub17_4_24_ok : tree19 sharpRay17 (1 : ℤ) ![32, 32, 0, 0] ![64, 64, 64, 64] sharpSub17_4_24 := by
  change (![32, 32, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (2 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![32, 32, 0, 0] (Function.update ![64, 64, 64, 64] (2 : I) 32) sharpSub17_4_12 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![32, 32, 0, 0] (2 : I) 32) ![64, 64, 64, 64] sharpSub17_4_23
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (2 : I) 32 = ![64, 64, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_4_12_ok
  · have eq : Function.update (![32, 32, 0, 0] : IV) (2 : I) 32 = ![32, 32, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_4_23_ok

end MathProofs.ConcaveCoverage.Box
