import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_14 : GridTree := .leaf (some (3 : M)) ![1, 1, 0, 1, 1, 1]
theorem sharpLeaf26_14_ok : tree19 sharpRay26 (1 : ℤ) ![32, 32, 0, 0] ![48, 48, 16, 16] sharpLeaf26_14 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 32, 0, 0] ![48, 48, 16, 16] (some (3 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def sharpLeaf26_13 : GridTree := .leaf (some (3 : M)) ![1, 1, 0, 1, 1, 1]
theorem sharpLeaf26_13_ok : tree19 sharpRay26 (1 : ℤ) ![32, 32, 0, 16] ![40, 40, 8, 32] sharpLeaf26_13 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 32, 0, 16] ![40, 40, 8, 32] (some (3 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def sharpLeaf26_12 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_12_ok : tree19 sharpRay26 (1 : ℤ) ![32, 32, 8, 16] ![40, 40, 16, 32] sharpLeaf26_12 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 32, 8, 16] ![40, 40, 16, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_62_3 : GridTree := .split 2 8 sharpLeaf26_13 sharpLeaf26_12
theorem sharpSub26_62_3_ok : tree19 sharpRay26 (1 : ℤ) ![32, 32, 0, 16] ![40, 40, 16, 32] sharpSub26_62_3 := by
  change (![32, 32, 0, 16] : IV) (2 : I) ≤ 8 ∧ 8 ≤ (![40, 40, 16, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 32, 0, 16] (Function.update ![40, 40, 16, 32] (2 : I) 8) sharpLeaf26_13 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 32, 0, 16] (2 : I) 8) ![40, 40, 16, 32] sharpLeaf26_12
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 40, 16, 32] : IV) (2 : I) 8 = ![40, 40, 8, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_13_ok
  · have eq : Function.update (![32, 32, 0, 16] : IV) (2 : I) 8 = ![32, 32, 8, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_12_ok

def sharpLeaf26_11 : GridTree := .leaf (some (3 : M)) ![1, 1, 0, 1, 1, 1]
theorem sharpLeaf26_11_ok : tree19 sharpRay26 (1 : ℤ) ![32, 40, 0, 16] ![40, 48, 16, 32] sharpLeaf26_11 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 40, 0, 16] ![40, 48, 16, 32] (some (3 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def sharpSub26_62_5 : GridTree := .split 1 40 sharpSub26_62_3 sharpLeaf26_11
theorem sharpSub26_62_5_ok : tree19 sharpRay26 (1 : ℤ) ![32, 32, 0, 16] ![40, 48, 16, 32] sharpSub26_62_5 := by
  change (![32, 32, 0, 16] : IV) (1 : I) ≤ 40 ∧ 40 ≤ (![40, 48, 16, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 32, 0, 16] (Function.update ![40, 48, 16, 32] (1 : I) 40) sharpSub26_62_3 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 32, 0, 16] (1 : I) 40) ![40, 48, 16, 32] sharpLeaf26_11
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 48, 16, 32] : IV) (1 : I) 40 = ![40, 40, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_62_3_ok
  · have eq : Function.update (![32, 32, 0, 16] : IV) (1 : I) 40 = ![32, 40, 0, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_11_ok

def sharpLeaf26_10 : GridTree := .leaf (some (3 : M)) ![1, 1, 0, 1, 1, 1]
theorem sharpLeaf26_10_ok : tree19 sharpRay26 (1 : ℤ) ![40, 32, 0, 16] ![48, 48, 16, 32] sharpLeaf26_10 := by
  change leaf19 sharpRay26 (1 : ℤ) ![40, 32, 0, 16] ![48, 48, 16, 32] (some (3 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def sharpSub26_62_7 : GridTree := .split 0 40 sharpSub26_62_5 sharpLeaf26_10
theorem sharpSub26_62_7_ok : tree19 sharpRay26 (1 : ℤ) ![32, 32, 0, 16] ![48, 48, 16, 32] sharpSub26_62_7 := by
  change (![32, 32, 0, 16] : IV) (0 : I) ≤ 40 ∧ 40 ≤ (![48, 48, 16, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 32, 0, 16] (Function.update ![48, 48, 16, 32] (0 : I) 40) sharpSub26_62_5 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 32, 0, 16] (0 : I) 40) ![48, 48, 16, 32] sharpLeaf26_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 48, 16, 32] : IV) (0 : I) 40 = ![40, 48, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_62_5_ok
  · have eq : Function.update (![32, 32, 0, 16] : IV) (0 : I) 40 = ![40, 32, 0, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_10_ok

def sharpSub26_62_8 : GridTree := .split 3 16 sharpLeaf26_14 sharpSub26_62_7
theorem sharpSub26_62_8_ok : tree19 sharpRay26 (1 : ℤ) ![32, 32, 0, 0] ![48, 48, 16, 32] sharpSub26_62_8 := by
  change (![32, 32, 0, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![48, 48, 16, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 32, 0, 0] (Function.update ![48, 48, 16, 32] (3 : I) 16) sharpLeaf26_14 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 32, 0, 0] (3 : I) 16) ![48, 48, 16, 32] sharpSub26_62_7
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 48, 16, 32] : IV) (3 : I) 16 = ![48, 48, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_14_ok
  · have eq : Function.update (![32, 32, 0, 0] : IV) (3 : I) 16 = ![32, 32, 0, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_62_7_ok

def sharpLeaf26_9 : GridTree := .leaf (some (3 : M)) ![1, 1, 0, 1, 1, 1]
theorem sharpLeaf26_9_ok : tree19 sharpRay26 (1 : ℤ) ![32, 32, 16, 0] ![40, 40, 24, 16] sharpLeaf26_9 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 32, 16, 0] ![40, 40, 24, 16] (some (3 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def sharpLeaf26_8 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_8_ok : tree19 sharpRay26 (1 : ℤ) ![32, 32, 24, 0] ![40, 40, 32, 16] sharpLeaf26_8 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 32, 24, 0] ![40, 40, 32, 16] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_62_11 : GridTree := .split 2 24 sharpLeaf26_9 sharpLeaf26_8
theorem sharpSub26_62_11_ok : tree19 sharpRay26 (1 : ℤ) ![32, 32, 16, 0] ![40, 40, 32, 16] sharpSub26_62_11 := by
  change (![32, 32, 16, 0] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![40, 40, 32, 16] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 32, 16, 0] (Function.update ![40, 40, 32, 16] (2 : I) 24) sharpLeaf26_9 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 32, 16, 0] (2 : I) 24) ![40, 40, 32, 16] sharpLeaf26_8
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 40, 32, 16] : IV) (2 : I) 24 = ![40, 40, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_9_ok
  · have eq : Function.update (![32, 32, 16, 0] : IV) (2 : I) 24 = ![32, 32, 24, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_8_ok

def sharpLeaf26_7 : GridTree := .leaf (some (3 : M)) ![1, 1, 0, 1, 1, 1]
theorem sharpLeaf26_7_ok : tree19 sharpRay26 (1 : ℤ) ![32, 40, 16, 0] ![40, 48, 32, 16] sharpLeaf26_7 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 40, 16, 0] ![40, 48, 32, 16] (some (3 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def sharpSub26_62_13 : GridTree := .split 1 40 sharpSub26_62_11 sharpLeaf26_7
theorem sharpSub26_62_13_ok : tree19 sharpRay26 (1 : ℤ) ![32, 32, 16, 0] ![40, 48, 32, 16] sharpSub26_62_13 := by
  change (![32, 32, 16, 0] : IV) (1 : I) ≤ 40 ∧ 40 ≤ (![40, 48, 32, 16] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 32, 16, 0] (Function.update ![40, 48, 32, 16] (1 : I) 40) sharpSub26_62_11 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 32, 16, 0] (1 : I) 40) ![40, 48, 32, 16] sharpLeaf26_7
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 48, 32, 16] : IV) (1 : I) 40 = ![40, 40, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_62_11_ok
  · have eq : Function.update (![32, 32, 16, 0] : IV) (1 : I) 40 = ![32, 40, 16, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_7_ok

def sharpLeaf26_6 : GridTree := .leaf (some (3 : M)) ![1, 1, 0, 1, 1, 1]
theorem sharpLeaf26_6_ok : tree19 sharpRay26 (1 : ℤ) ![40, 32, 16, 0] ![48, 48, 32, 16] sharpLeaf26_6 := by
  change leaf19 sharpRay26 (1 : ℤ) ![40, 32, 16, 0] ![48, 48, 32, 16] (some (3 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def sharpSub26_62_15 : GridTree := .split 0 40 sharpSub26_62_13 sharpLeaf26_6
theorem sharpSub26_62_15_ok : tree19 sharpRay26 (1 : ℤ) ![32, 32, 16, 0] ![48, 48, 32, 16] sharpSub26_62_15 := by
  change (![32, 32, 16, 0] : IV) (0 : I) ≤ 40 ∧ 40 ≤ (![48, 48, 32, 16] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 32, 16, 0] (Function.update ![48, 48, 32, 16] (0 : I) 40) sharpSub26_62_13 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 32, 16, 0] (0 : I) 40) ![48, 48, 32, 16] sharpLeaf26_6
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 48, 32, 16] : IV) (0 : I) 40 = ![40, 48, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_62_13_ok
  · have eq : Function.update (![32, 32, 16, 0] : IV) (0 : I) 40 = ![40, 32, 16, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_6_ok

def sharpLeaf26_5 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_5_ok : tree19 sharpRay26 (1 : ℤ) ![32, 32, 16, 16] ![48, 48, 32, 32] sharpLeaf26_5 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 32, 16, 16] ![48, 48, 32, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_62_17 : GridTree := .split 3 16 sharpSub26_62_15 sharpLeaf26_5
theorem sharpSub26_62_17_ok : tree19 sharpRay26 (1 : ℤ) ![32, 32, 16, 0] ![48, 48, 32, 32] sharpSub26_62_17 := by
  change (![32, 32, 16, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![48, 48, 32, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 32, 16, 0] (Function.update ![48, 48, 32, 32] (3 : I) 16) sharpSub26_62_15 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 32, 16, 0] (3 : I) 16) ![48, 48, 32, 32] sharpLeaf26_5
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 48, 32, 32] : IV) (3 : I) 16 = ![48, 48, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_62_15_ok
  · have eq : Function.update (![32, 32, 16, 0] : IV) (3 : I) 16 = ![32, 32, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_5_ok

def sharpSub26_62_18 : GridTree := .split 2 16 sharpSub26_62_8 sharpSub26_62_17
theorem sharpSub26_62_18_ok : tree19 sharpRay26 (1 : ℤ) ![32, 32, 0, 0] ![48, 48, 32, 32] sharpSub26_62_18 := by
  change (![32, 32, 0, 0] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![48, 48, 32, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 32, 0, 0] (Function.update ![48, 48, 32, 32] (2 : I) 16) sharpSub26_62_8 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 32, 0, 0] (2 : I) 16) ![48, 48, 32, 32] sharpSub26_62_17
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 48, 32, 32] : IV) (2 : I) 16 = ![48, 48, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_62_8_ok
  · have eq : Function.update (![32, 32, 0, 0] : IV) (2 : I) 16 = ![32, 32, 16, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_62_17_ok

def sharpLeaf26_4 : GridTree := .leaf (some (0 : M)) ![1, 1, 0, 1, 1, 1]
theorem sharpLeaf26_4_ok : tree19 sharpRay26 (1 : ℤ) ![32, 48, 0, 0] ![48, 64, 16, 32] sharpLeaf26_4 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 48, 0, 0] ![48, 64, 16, 32] (some (0 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def sharpLeaf26_3 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_3_ok : tree19 sharpRay26 (1 : ℤ) ![32, 48, 16, 0] ![48, 64, 32, 32] sharpLeaf26_3 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 48, 16, 0] ![48, 64, 32, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_62_21 : GridTree := .split 2 16 sharpLeaf26_4 sharpLeaf26_3
theorem sharpSub26_62_21_ok : tree19 sharpRay26 (1 : ℤ) ![32, 48, 0, 0] ![48, 64, 32, 32] sharpSub26_62_21 := by
  change (![32, 48, 0, 0] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![48, 64, 32, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 48, 0, 0] (Function.update ![48, 64, 32, 32] (2 : I) 16) sharpLeaf26_4 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 48, 0, 0] (2 : I) 16) ![48, 64, 32, 32] sharpLeaf26_3
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 64, 32, 32] : IV) (2 : I) 16 = ![48, 64, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_4_ok
  · have eq : Function.update (![32, 48, 0, 0] : IV) (2 : I) 16 = ![32, 48, 16, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_3_ok

def sharpSub26_62_22 : GridTree := .split 1 48 sharpSub26_62_18 sharpSub26_62_21
theorem sharpSub26_62_22_ok : tree19 sharpRay26 (1 : ℤ) ![32, 32, 0, 0] ![48, 64, 32, 32] sharpSub26_62_22 := by
  change (![32, 32, 0, 0] : IV) (1 : I) ≤ 48 ∧ 48 ≤ (![48, 64, 32, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 32, 0, 0] (Function.update ![48, 64, 32, 32] (1 : I) 48) sharpSub26_62_18 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 32, 0, 0] (1 : I) 48) ![48, 64, 32, 32] sharpSub26_62_21
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 64, 32, 32] : IV) (1 : I) 48 = ![48, 48, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_62_18_ok
  · have eq : Function.update (![32, 32, 0, 0] : IV) (1 : I) 48 = ![32, 48, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_62_21_ok

def sharpLeaf26_2 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_2_ok : tree19 sharpRay26 (1 : ℤ) ![48, 32, 0, 0] ![64, 64, 32, 32] sharpLeaf26_2 := by
  change leaf19 sharpRay26 (1 : ℤ) ![48, 32, 0, 0] ![64, 64, 32, 32] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_62_24 : GridTree := .split 0 48 sharpSub26_62_22 sharpLeaf26_2
theorem sharpSub26_62_24_ok : tree19 sharpRay26 (1 : ℤ) ![32, 32, 0, 0] ![64, 64, 32, 32] sharpSub26_62_24 := by
  change (![32, 32, 0, 0] : IV) (0 : I) ≤ 48 ∧ 48 ≤ (![64, 64, 32, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 32, 0, 0] (Function.update ![64, 64, 32, 32] (0 : I) 48) sharpSub26_62_22 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 32, 0, 0] (0 : I) 48) ![64, 64, 32, 32] sharpLeaf26_2
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 32, 32] : IV) (0 : I) 48 = ![48, 64, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_62_22_ok
  · have eq : Function.update (![32, 32, 0, 0] : IV) (0 : I) 48 = ![48, 32, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_2_ok

def sharpLeaf26_1 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_1_ok : tree19 sharpRay26 (1 : ℤ) ![32, 32, 0, 32] ![64, 64, 32, 64] sharpLeaf26_1 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 32, 0, 32] ![64, 64, 32, 64] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_62_26 : GridTree := .split 3 32 sharpSub26_62_24 sharpLeaf26_1
theorem sharpSub26_62_26_ok : tree19 sharpRay26 (1 : ℤ) ![32, 32, 0, 0] ![64, 64, 32, 64] sharpSub26_62_26 := by
  change (![32, 32, 0, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 32, 64] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 32, 0, 0] (Function.update ![64, 64, 32, 64] (3 : I) 32) sharpSub26_62_24 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 32, 0, 0] (3 : I) 32) ![64, 64, 32, 64] sharpLeaf26_1
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 32, 64] : IV) (3 : I) 32 = ![64, 64, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_62_24_ok
  · have eq : Function.update (![32, 32, 0, 0] : IV) (3 : I) 32 = ![32, 32, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_1_ok

end MathProofs.ConcaveCoverage.Box
