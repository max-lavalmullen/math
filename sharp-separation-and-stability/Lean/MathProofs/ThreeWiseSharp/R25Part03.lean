import MathProofs.ThreeWiseSharp.Ray25

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf25_12 : GridTree := .leaf (some (3 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf25_12_ok : tree19 sharpRay25 (2 : ℤ) ![32, 32, 0, 0] ![48, 64, 32, 32] sharpLeaf25_12 := by
  change leaf19 sharpRay25 (2 : ℤ) ![32, 32, 0, 0] ![48, 64, 32, 32] (some (3 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf25_11 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf25_11_ok : tree19 sharpRay25 (2 : ℤ) ![48, 32, 0, 0] ![64, 48, 32, 32] sharpLeaf25_11 := by
  change leaf19 sharpRay25 (2 : ℤ) ![48, 32, 0, 0] ![64, 48, 32, 32] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf25_10 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf25_10_ok : tree19 sharpRay25 (2 : ℤ) ![48, 48, 0, 0] ![64, 64, 32, 32] sharpLeaf25_10 := by
  change leaf19 sharpRay25 (2 : ℤ) ![48, 48, 0, 0] ![64, 64, 32, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub25_3_3 : GridTree := .split 1 48 sharpLeaf25_11 sharpLeaf25_10
theorem sharpSub25_3_3_ok : tree19 sharpRay25 (2 : ℤ) ![48, 32, 0, 0] ![64, 64, 32, 32] sharpSub25_3_3 := by
  change (![48, 32, 0, 0] : IV) (1 : I) ≤ 48 ∧ 48 ≤ (![64, 64, 32, 32] : IV) (1 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![48, 32, 0, 0] (Function.update ![64, 64, 32, 32] (1 : I) 48) sharpLeaf25_11 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![48, 32, 0, 0] (1 : I) 48) ![64, 64, 32, 32] sharpLeaf25_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 32, 32] : IV) (1 : I) 48 = ![64, 48, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_11_ok
  · have eq : Function.update (![48, 32, 0, 0] : IV) (1 : I) 48 = ![48, 48, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_10_ok

def sharpSub25_3_4 : GridTree := .split 0 48 sharpLeaf25_12 sharpSub25_3_3
theorem sharpSub25_3_4_ok : tree19 sharpRay25 (2 : ℤ) ![32, 32, 0, 0] ![64, 64, 32, 32] sharpSub25_3_4 := by
  change (![32, 32, 0, 0] : IV) (0 : I) ≤ 48 ∧ 48 ≤ (![64, 64, 32, 32] : IV) (0 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![32, 32, 0, 0] (Function.update ![64, 64, 32, 32] (0 : I) 48) sharpLeaf25_12 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![32, 32, 0, 0] (0 : I) 48) ![64, 64, 32, 32] sharpSub25_3_3
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 32, 32] : IV) (0 : I) 48 = ![48, 64, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_12_ok
  · have eq : Function.update (![32, 32, 0, 0] : IV) (0 : I) 48 = ![48, 32, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_3_3_ok

def sharpLeaf25_9 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf25_9_ok : tree19 sharpRay25 (2 : ℤ) ![32, 32, 0, 32] ![48, 48, 16, 64] sharpLeaf25_9 := by
  change leaf19 sharpRay25 (2 : ℤ) ![32, 32, 0, 32] ![48, 48, 16, 64] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf25_8 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf25_8_ok : tree19 sharpRay25 (2 : ℤ) ![32, 32, 16, 32] ![48, 48, 32, 64] sharpLeaf25_8 := by
  change leaf19 sharpRay25 (2 : ℤ) ![32, 32, 16, 32] ![48, 48, 32, 64] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub25_3_7 : GridTree := .split 2 16 sharpLeaf25_9 sharpLeaf25_8
theorem sharpSub25_3_7_ok : tree19 sharpRay25 (2 : ℤ) ![32, 32, 0, 32] ![48, 48, 32, 64] sharpSub25_3_7 := by
  change (![32, 32, 0, 32] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![48, 48, 32, 64] : IV) (2 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![32, 32, 0, 32] (Function.update ![48, 48, 32, 64] (2 : I) 16) sharpLeaf25_9 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![32, 32, 0, 32] (2 : I) 16) ![48, 48, 32, 64] sharpLeaf25_8
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 48, 32, 64] : IV) (2 : I) 16 = ![48, 48, 16, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_9_ok
  · have eq : Function.update (![32, 32, 0, 32] : IV) (2 : I) 16 = ![32, 32, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_8_ok

def sharpLeaf25_7 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf25_7_ok : tree19 sharpRay25 (2 : ℤ) ![32, 48, 0, 32] ![48, 64, 32, 64] sharpLeaf25_7 := by
  change leaf19 sharpRay25 (2 : ℤ) ![32, 48, 0, 32] ![48, 64, 32, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub25_3_9 : GridTree := .split 1 48 sharpSub25_3_7 sharpLeaf25_7
theorem sharpSub25_3_9_ok : tree19 sharpRay25 (2 : ℤ) ![32, 32, 0, 32] ![48, 64, 32, 64] sharpSub25_3_9 := by
  change (![32, 32, 0, 32] : IV) (1 : I) ≤ 48 ∧ 48 ≤ (![48, 64, 32, 64] : IV) (1 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![32, 32, 0, 32] (Function.update ![48, 64, 32, 64] (1 : I) 48) sharpSub25_3_7 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![32, 32, 0, 32] (1 : I) 48) ![48, 64, 32, 64] sharpLeaf25_7
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 64, 32, 64] : IV) (1 : I) 48 = ![48, 48, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_3_7_ok
  · have eq : Function.update (![32, 32, 0, 32] : IV) (1 : I) 48 = ![32, 48, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_7_ok

def sharpLeaf25_6 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf25_6_ok : tree19 sharpRay25 (2 : ℤ) ![48, 32, 0, 32] ![64, 64, 32, 64] sharpLeaf25_6 := by
  change leaf19 sharpRay25 (2 : ℤ) ![48, 32, 0, 32] ![64, 64, 32, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub25_3_11 : GridTree := .split 0 48 sharpSub25_3_9 sharpLeaf25_6
theorem sharpSub25_3_11_ok : tree19 sharpRay25 (2 : ℤ) ![32, 32, 0, 32] ![64, 64, 32, 64] sharpSub25_3_11 := by
  change (![32, 32, 0, 32] : IV) (0 : I) ≤ 48 ∧ 48 ≤ (![64, 64, 32, 64] : IV) (0 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![32, 32, 0, 32] (Function.update ![64, 64, 32, 64] (0 : I) 48) sharpSub25_3_9 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![32, 32, 0, 32] (0 : I) 48) ![64, 64, 32, 64] sharpLeaf25_6
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 32, 64] : IV) (0 : I) 48 = ![48, 64, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_3_9_ok
  · have eq : Function.update (![32, 32, 0, 32] : IV) (0 : I) 48 = ![48, 32, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_6_ok

def sharpSub25_3_12 : GridTree := .split 3 32 sharpSub25_3_4 sharpSub25_3_11
theorem sharpSub25_3_12_ok : tree19 sharpRay25 (2 : ℤ) ![32, 32, 0, 0] ![64, 64, 32, 64] sharpSub25_3_12 := by
  change (![32, 32, 0, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 32, 64] : IV) (3 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![32, 32, 0, 0] (Function.update ![64, 64, 32, 64] (3 : I) 32) sharpSub25_3_4 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![32, 32, 0, 0] (3 : I) 32) ![64, 64, 32, 64] sharpSub25_3_11
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 32, 64] : IV) (3 : I) 32 = ![64, 64, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_3_4_ok
  · have eq : Function.update (![32, 32, 0, 0] : IV) (3 : I) 32 = ![32, 32, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_3_11_ok

def sharpLeaf25_5 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem sharpLeaf25_5_ok : tree19 sharpRay25 (2 : ℤ) ![32, 32, 32, 0] ![48, 48, 48, 16] sharpLeaf25_5 := by
  change leaf19 sharpRay25 (2 : ℤ) ![32, 32, 32, 0] ![48, 48, 48, 16] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf25_4 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf25_4_ok : tree19 sharpRay25 (2 : ℤ) ![32, 32, 32, 16] ![48, 48, 48, 32] sharpLeaf25_4 := by
  change leaf19 sharpRay25 (2 : ℤ) ![32, 32, 32, 16] ![48, 48, 48, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub25_3_15 : GridTree := .split 3 16 sharpLeaf25_5 sharpLeaf25_4
theorem sharpSub25_3_15_ok : tree19 sharpRay25 (2 : ℤ) ![32, 32, 32, 0] ![48, 48, 48, 32] sharpSub25_3_15 := by
  change (![32, 32, 32, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![48, 48, 48, 32] : IV) (3 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![32, 32, 32, 0] (Function.update ![48, 48, 48, 32] (3 : I) 16) sharpLeaf25_5 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![32, 32, 32, 0] (3 : I) 16) ![48, 48, 48, 32] sharpLeaf25_4
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 48, 48, 32] : IV) (3 : I) 16 = ![48, 48, 48, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_5_ok
  · have eq : Function.update (![32, 32, 32, 0] : IV) (3 : I) 16 = ![32, 32, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_4_ok

def sharpLeaf25_3 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf25_3_ok : tree19 sharpRay25 (2 : ℤ) ![32, 32, 48, 0] ![48, 48, 64, 32] sharpLeaf25_3 := by
  change leaf19 sharpRay25 (2 : ℤ) ![32, 32, 48, 0] ![48, 48, 64, 32] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub25_3_17 : GridTree := .split 2 48 sharpSub25_3_15 sharpLeaf25_3
theorem sharpSub25_3_17_ok : tree19 sharpRay25 (2 : ℤ) ![32, 32, 32, 0] ![48, 48, 64, 32] sharpSub25_3_17 := by
  change (![32, 32, 32, 0] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![48, 48, 64, 32] : IV) (2 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![32, 32, 32, 0] (Function.update ![48, 48, 64, 32] (2 : I) 48) sharpSub25_3_15 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![32, 32, 32, 0] (2 : I) 48) ![48, 48, 64, 32] sharpLeaf25_3
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 48, 64, 32] : IV) (2 : I) 48 = ![48, 48, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_3_15_ok
  · have eq : Function.update (![32, 32, 32, 0] : IV) (2 : I) 48 = ![32, 32, 48, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_3_ok

def sharpLeaf25_2 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf25_2_ok : tree19 sharpRay25 (2 : ℤ) ![32, 48, 32, 0] ![48, 64, 64, 32] sharpLeaf25_2 := by
  change leaf19 sharpRay25 (2 : ℤ) ![32, 48, 32, 0] ![48, 64, 64, 32] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub25_3_19 : GridTree := .split 1 48 sharpSub25_3_17 sharpLeaf25_2
theorem sharpSub25_3_19_ok : tree19 sharpRay25 (2 : ℤ) ![32, 32, 32, 0] ![48, 64, 64, 32] sharpSub25_3_19 := by
  change (![32, 32, 32, 0] : IV) (1 : I) ≤ 48 ∧ 48 ≤ (![48, 64, 64, 32] : IV) (1 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![32, 32, 32, 0] (Function.update ![48, 64, 64, 32] (1 : I) 48) sharpSub25_3_17 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![32, 32, 32, 0] (1 : I) 48) ![48, 64, 64, 32] sharpLeaf25_2
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 64, 64, 32] : IV) (1 : I) 48 = ![48, 48, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_3_17_ok
  · have eq : Function.update (![32, 32, 32, 0] : IV) (1 : I) 48 = ![32, 48, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_2_ok

def sharpLeaf25_1 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf25_1_ok : tree19 sharpRay25 (2 : ℤ) ![48, 32, 32, 0] ![64, 64, 64, 32] sharpLeaf25_1 := by
  change leaf19 sharpRay25 (2 : ℤ) ![48, 32, 32, 0] ![64, 64, 64, 32] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub25_3_21 : GridTree := .split 0 48 sharpSub25_3_19 sharpLeaf25_1
theorem sharpSub25_3_21_ok : tree19 sharpRay25 (2 : ℤ) ![32, 32, 32, 0] ![64, 64, 64, 32] sharpSub25_3_21 := by
  change (![32, 32, 32, 0] : IV) (0 : I) ≤ 48 ∧ 48 ≤ (![64, 64, 64, 32] : IV) (0 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![32, 32, 32, 0] (Function.update ![64, 64, 64, 32] (0 : I) 48) sharpSub25_3_19 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![32, 32, 32, 0] (0 : I) 48) ![64, 64, 64, 32] sharpLeaf25_1
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 32] : IV) (0 : I) 48 = ![48, 64, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_3_19_ok
  · have eq : Function.update (![32, 32, 32, 0] : IV) (0 : I) 48 = ![48, 32, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_1_ok

def sharpLeaf25_0 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf25_0_ok : tree19 sharpRay25 (2 : ℤ) ![32, 32, 32, 32] ![64, 64, 64, 64] sharpLeaf25_0 := by
  change leaf19 sharpRay25 (2 : ℤ) ![32, 32, 32, 32] ![64, 64, 64, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub25_3_23 : GridTree := .split 3 32 sharpSub25_3_21 sharpLeaf25_0
theorem sharpSub25_3_23_ok : tree19 sharpRay25 (2 : ℤ) ![32, 32, 32, 0] ![64, 64, 64, 64] sharpSub25_3_23 := by
  change (![32, 32, 32, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (3 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![32, 32, 32, 0] (Function.update ![64, 64, 64, 64] (3 : I) 32) sharpSub25_3_21 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![32, 32, 32, 0] (3 : I) 32) ![64, 64, 64, 64] sharpLeaf25_0
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (3 : I) 32 = ![64, 64, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_3_21_ok
  · have eq : Function.update (![32, 32, 32, 0] : IV) (3 : I) 32 = ![32, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf25_0_ok

def sharpSub25_3_24 : GridTree := .split 2 32 sharpSub25_3_12 sharpSub25_3_23
theorem sharpSub25_3_24_ok : tree19 sharpRay25 (2 : ℤ) ![32, 32, 0, 0] ![64, 64, 64, 64] sharpSub25_3_24 := by
  change (![32, 32, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (2 : I) ∧
    tree19 sharpRay25 (2 : ℤ) ![32, 32, 0, 0] (Function.update ![64, 64, 64, 64] (2 : I) 32) sharpSub25_3_12 ∧
    tree19 sharpRay25 (2 : ℤ) (Function.update ![32, 32, 0, 0] (2 : I) 32) ![64, 64, 64, 64] sharpSub25_3_23
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (2 : I) 32 = ![64, 64, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_3_12_ok
  · have eq : Function.update (![32, 32, 0, 0] : IV) (2 : I) 32 = ![32, 32, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub25_3_23_ok

end MathProofs.ConcaveCoverage.Box
