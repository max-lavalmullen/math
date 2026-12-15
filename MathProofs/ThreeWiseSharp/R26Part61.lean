import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_26 : GridTree := .leaf (some (3 : M)) ![1, 1, 1, 0, 1, 1]
theorem sharpLeaf26_26_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 32, 0] ![48, 16, 48, 16] sharpLeaf26_26 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 0, 32, 0] ![48, 16, 48, 16] (some (3 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def sharpLeaf26_25 : GridTree := .leaf (some (5 : M)) ![1, 1, 1, 0, 1, 1]
theorem sharpLeaf26_25_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 32, 16] ![40, 8, 48, 32] sharpLeaf26_25 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 0, 32, 16] ![40, 8, 48, 32] (some (5 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def sharpLeaf26_24 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_24_ok : tree19 sharpRay26 (1 : ℤ) ![32, 8, 32, 16] ![40, 16, 48, 32] sharpLeaf26_24 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 8, 32, 16] ![40, 16, 48, 32] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_61_3 : GridTree := .split 1 8 sharpLeaf26_25 sharpLeaf26_24
theorem sharpSub26_61_3_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 32, 16] ![40, 16, 48, 32] sharpSub26_61_3 := by
  change (![32, 0, 32, 16] : IV) (1 : I) ≤ 8 ∧ 8 ≤ (![40, 16, 48, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 0, 32, 16] (Function.update ![40, 16, 48, 32] (1 : I) 8) sharpLeaf26_25 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 0, 32, 16] (1 : I) 8) ![40, 16, 48, 32] sharpLeaf26_24
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 16, 48, 32] : IV) (1 : I) 8 = ![40, 8, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_25_ok
  · have eq : Function.update (![32, 0, 32, 16] : IV) (1 : I) 8 = ![32, 8, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_24_ok

def sharpLeaf26_23 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_23_ok : tree19 sharpRay26 (1 : ℤ) ![40, 0, 32, 16] ![48, 16, 48, 32] sharpLeaf26_23 := by
  change leaf19 sharpRay26 (1 : ℤ) ![40, 0, 32, 16] ![48, 16, 48, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_61_5 : GridTree := .split 0 40 sharpSub26_61_3 sharpLeaf26_23
theorem sharpSub26_61_5_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 32, 16] ![48, 16, 48, 32] sharpSub26_61_5 := by
  change (![32, 0, 32, 16] : IV) (0 : I) ≤ 40 ∧ 40 ≤ (![48, 16, 48, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 0, 32, 16] (Function.update ![48, 16, 48, 32] (0 : I) 40) sharpSub26_61_3 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 0, 32, 16] (0 : I) 40) ![48, 16, 48, 32] sharpLeaf26_23
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 16, 48, 32] : IV) (0 : I) 40 = ![40, 16, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_61_3_ok
  · have eq : Function.update (![32, 0, 32, 16] : IV) (0 : I) 40 = ![40, 0, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_23_ok

def sharpSub26_61_6 : GridTree := .split 3 16 sharpLeaf26_26 sharpSub26_61_5
theorem sharpSub26_61_6_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 32, 0] ![48, 16, 48, 32] sharpSub26_61_6 := by
  change (![32, 0, 32, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![48, 16, 48, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 0, 32, 0] (Function.update ![48, 16, 48, 32] (3 : I) 16) sharpLeaf26_26 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 0, 32, 0] (3 : I) 16) ![48, 16, 48, 32] sharpSub26_61_5
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 16, 48, 32] : IV) (3 : I) 16 = ![48, 16, 48, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_26_ok
  · have eq : Function.update (![32, 0, 32, 0] : IV) (3 : I) 16 = ![32, 0, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_61_5_ok

def sharpLeaf26_22 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 0, 1, 1]
theorem sharpLeaf26_22_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 48, 0] ![48, 16, 64, 32] sharpLeaf26_22 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 0, 48, 0] ![48, 16, 64, 32] (some (0 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def sharpSub26_61_8 : GridTree := .split 2 48 sharpSub26_61_6 sharpLeaf26_22
theorem sharpSub26_61_8_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 32, 0] ![48, 16, 64, 32] sharpSub26_61_8 := by
  change (![32, 0, 32, 0] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![48, 16, 64, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 0, 32, 0] (Function.update ![48, 16, 64, 32] (2 : I) 48) sharpSub26_61_6 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 0, 32, 0] (2 : I) 48) ![48, 16, 64, 32] sharpLeaf26_22
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 16, 64, 32] : IV) (2 : I) 48 = ![48, 16, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_61_6_ok
  · have eq : Function.update (![32, 0, 32, 0] : IV) (2 : I) 48 = ![32, 0, 48, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_22_ok

def sharpLeaf26_21 : GridTree := .leaf (some (3 : M)) ![1, 1, 1, 0, 1, 1]
theorem sharpLeaf26_21_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 32, 0] ![40, 24, 48, 16] sharpLeaf26_21 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 16, 32, 0] ![40, 24, 48, 16] (some (3 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def sharpLeaf26_20 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_20_ok : tree19 sharpRay26 (1 : ℤ) ![32, 24, 32, 0] ![40, 32, 48, 16] sharpLeaf26_20 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 24, 32, 0] ![40, 32, 48, 16] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_61_11 : GridTree := .split 1 24 sharpLeaf26_21 sharpLeaf26_20
theorem sharpSub26_61_11_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 32, 0] ![40, 32, 48, 16] sharpSub26_61_11 := by
  change (![32, 16, 32, 0] : IV) (1 : I) ≤ 24 ∧ 24 ≤ (![40, 32, 48, 16] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 16, 32, 0] (Function.update ![40, 32, 48, 16] (1 : I) 24) sharpLeaf26_21 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 16, 32, 0] (1 : I) 24) ![40, 32, 48, 16] sharpLeaf26_20
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 32, 48, 16] : IV) (1 : I) 24 = ![40, 24, 48, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_21_ok
  · have eq : Function.update (![32, 16, 32, 0] : IV) (1 : I) 24 = ![32, 24, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_20_ok

def sharpLeaf26_19 : GridTree := .leaf (some (3 : M)) ![1, 1, 1, 0, 1, 1]
theorem sharpLeaf26_19_ok : tree19 sharpRay26 (1 : ℤ) ![40, 16, 32, 0] ![48, 32, 48, 16] sharpLeaf26_19 := by
  change leaf19 sharpRay26 (1 : ℤ) ![40, 16, 32, 0] ![48, 32, 48, 16] (some (3 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def sharpSub26_61_13 : GridTree := .split 0 40 sharpSub26_61_11 sharpLeaf26_19
theorem sharpSub26_61_13_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 32, 0] ![48, 32, 48, 16] sharpSub26_61_13 := by
  change (![32, 16, 32, 0] : IV) (0 : I) ≤ 40 ∧ 40 ≤ (![48, 32, 48, 16] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 16, 32, 0] (Function.update ![48, 32, 48, 16] (0 : I) 40) sharpSub26_61_11 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 16, 32, 0] (0 : I) 40) ![48, 32, 48, 16] sharpLeaf26_19
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 48, 16] : IV) (0 : I) 40 = ![40, 32, 48, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_61_11_ok
  · have eq : Function.update (![32, 16, 32, 0] : IV) (0 : I) 40 = ![40, 16, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_19_ok

def sharpLeaf26_18 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_18_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 32, 16] ![48, 32, 48, 32] sharpLeaf26_18 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 16, 32, 16] ![48, 32, 48, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_61_15 : GridTree := .split 3 16 sharpSub26_61_13 sharpLeaf26_18
theorem sharpSub26_61_15_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 32, 0] ![48, 32, 48, 32] sharpSub26_61_15 := by
  change (![32, 16, 32, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![48, 32, 48, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 16, 32, 0] (Function.update ![48, 32, 48, 32] (3 : I) 16) sharpSub26_61_13 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 16, 32, 0] (3 : I) 16) ![48, 32, 48, 32] sharpLeaf26_18
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 48, 32] : IV) (3 : I) 16 = ![48, 32, 48, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_61_13_ok
  · have eq : Function.update (![32, 16, 32, 0] : IV) (3 : I) 16 = ![32, 16, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_18_ok

def sharpLeaf26_17 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_17_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 48, 0] ![48, 32, 64, 32] sharpLeaf26_17 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 16, 48, 0] ![48, 32, 64, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_61_17 : GridTree := .split 2 48 sharpSub26_61_15 sharpLeaf26_17
theorem sharpSub26_61_17_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 32, 0] ![48, 32, 64, 32] sharpSub26_61_17 := by
  change (![32, 16, 32, 0] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![48, 32, 64, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 16, 32, 0] (Function.update ![48, 32, 64, 32] (2 : I) 48) sharpSub26_61_15 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 16, 32, 0] (2 : I) 48) ![48, 32, 64, 32] sharpLeaf26_17
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 64, 32] : IV) (2 : I) 48 = ![48, 32, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_61_15_ok
  · have eq : Function.update (![32, 16, 32, 0] : IV) (2 : I) 48 = ![32, 16, 48, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_17_ok

def sharpSub26_61_18 : GridTree := .split 1 16 sharpSub26_61_8 sharpSub26_61_17
theorem sharpSub26_61_18_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 32, 0] ![48, 32, 64, 32] sharpSub26_61_18 := by
  change (![32, 0, 32, 0] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![48, 32, 64, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 0, 32, 0] (Function.update ![48, 32, 64, 32] (1 : I) 16) sharpSub26_61_8 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 0, 32, 0] (1 : I) 16) ![48, 32, 64, 32] sharpSub26_61_17
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 64, 32] : IV) (1 : I) 16 = ![48, 16, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_61_8_ok
  · have eq : Function.update (![32, 0, 32, 0] : IV) (1 : I) 16 = ![32, 16, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_61_17_ok

def sharpLeaf26_16 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_16_ok : tree19 sharpRay26 (1 : ℤ) ![48, 0, 32, 0] ![64, 32, 64, 32] sharpLeaf26_16 := by
  change leaf19 sharpRay26 (1 : ℤ) ![48, 0, 32, 0] ![64, 32, 64, 32] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_61_20 : GridTree := .split 0 48 sharpSub26_61_18 sharpLeaf26_16
theorem sharpSub26_61_20_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 32, 0] ![64, 32, 64, 32] sharpSub26_61_20 := by
  change (![32, 0, 32, 0] : IV) (0 : I) ≤ 48 ∧ 48 ≤ (![64, 32, 64, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 0, 32, 0] (Function.update ![64, 32, 64, 32] (0 : I) 48) sharpSub26_61_18 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 0, 32, 0] (0 : I) 48) ![64, 32, 64, 32] sharpLeaf26_16
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 64, 32] : IV) (0 : I) 48 = ![48, 32, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_61_18_ok
  · have eq : Function.update (![32, 0, 32, 0] : IV) (0 : I) 48 = ![48, 0, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_16_ok

def sharpLeaf26_15 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_15_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 32, 32] ![64, 32, 64, 64] sharpLeaf26_15 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 0, 32, 32] ![64, 32, 64, 64] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_61_22 : GridTree := .split 3 32 sharpSub26_61_20 sharpLeaf26_15
theorem sharpSub26_61_22_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 32, 0] ![64, 32, 64, 64] sharpSub26_61_22 := by
  change (![32, 0, 32, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![64, 32, 64, 64] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 0, 32, 0] (Function.update ![64, 32, 64, 64] (3 : I) 32) sharpSub26_61_20 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 0, 32, 0] (3 : I) 32) ![64, 32, 64, 64] sharpLeaf26_15
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 64, 64] : IV) (3 : I) 32 = ![64, 32, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_61_20_ok
  · have eq : Function.update (![32, 0, 32, 0] : IV) (3 : I) 32 = ![32, 0, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_15_ok

end MathProofs.ConcaveCoverage.Box
