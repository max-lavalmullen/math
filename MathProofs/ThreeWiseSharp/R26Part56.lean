import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_61 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_61_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 16, 0] ![40, 24, 24, 16] sharpLeaf26_61 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 16, 16, 0] ![40, 24, 24, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_60 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_60_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 24, 0] ![40, 24, 32, 8] sharpLeaf26_60 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 16, 24, 0] ![40, 24, 32, 8] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_59 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_59_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 24, 8] ![36, 20, 32, 16] sharpLeaf26_59 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 16, 24, 8] ![36, 20, 32, 16] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_58 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_58_ok : tree19 sharpRay26 (1 : ℤ) ![32, 20, 24, 8] ![36, 24, 28, 16] sharpLeaf26_58 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 20, 24, 8] ![36, 24, 28, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_57 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_57_ok : tree19 sharpRay26 (1 : ℤ) ![32, 20, 28, 8] ![36, 24, 32, 16] sharpLeaf26_57 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 20, 28, 8] ![36, 24, 32, 16] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_56_5 : GridTree := .split 2 28 sharpLeaf26_58 sharpLeaf26_57
theorem sharpSub26_56_5_ok : tree19 sharpRay26 (1 : ℤ) ![32, 20, 24, 8] ![36, 24, 32, 16] sharpSub26_56_5 := by
  change (![32, 20, 24, 8] : IV) (2 : I) ≤ 28 ∧ 28 ≤ (![36, 24, 32, 16] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 20, 24, 8] (Function.update ![36, 24, 32, 16] (2 : I) 28) sharpLeaf26_58 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 20, 24, 8] (2 : I) 28) ![36, 24, 32, 16] sharpLeaf26_57
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![36, 24, 32, 16] : IV) (2 : I) 28 = ![36, 24, 28, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_58_ok
  · have eq : Function.update (![32, 20, 24, 8] : IV) (2 : I) 28 = ![32, 20, 28, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_57_ok

def sharpSub26_56_6 : GridTree := .split 1 20 sharpLeaf26_59 sharpSub26_56_5
theorem sharpSub26_56_6_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 24, 8] ![36, 24, 32, 16] sharpSub26_56_6 := by
  change (![32, 16, 24, 8] : IV) (1 : I) ≤ 20 ∧ 20 ≤ (![36, 24, 32, 16] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 16, 24, 8] (Function.update ![36, 24, 32, 16] (1 : I) 20) sharpLeaf26_59 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 16, 24, 8] (1 : I) 20) ![36, 24, 32, 16] sharpSub26_56_5
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![36, 24, 32, 16] : IV) (1 : I) 20 = ![36, 20, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_59_ok
  · have eq : Function.update (![32, 16, 24, 8] : IV) (1 : I) 20 = ![32, 20, 24, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_56_5_ok

def sharpLeaf26_56 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_56_ok : tree19 sharpRay26 (1 : ℤ) ![36, 16, 24, 8] ![40, 24, 32, 16] sharpLeaf26_56 := by
  change leaf19 sharpRay26 (1 : ℤ) ![36, 16, 24, 8] ![40, 24, 32, 16] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_56_8 : GridTree := .split 0 36 sharpSub26_56_6 sharpLeaf26_56
theorem sharpSub26_56_8_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 24, 8] ![40, 24, 32, 16] sharpSub26_56_8 := by
  change (![32, 16, 24, 8] : IV) (0 : I) ≤ 36 ∧ 36 ≤ (![40, 24, 32, 16] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 16, 24, 8] (Function.update ![40, 24, 32, 16] (0 : I) 36) sharpSub26_56_6 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 16, 24, 8] (0 : I) 36) ![40, 24, 32, 16] sharpLeaf26_56
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 24, 32, 16] : IV) (0 : I) 36 = ![36, 24, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_56_6_ok
  · have eq : Function.update (![32, 16, 24, 8] : IV) (0 : I) 36 = ![36, 16, 24, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_56_ok

def sharpSub26_56_9 : GridTree := .split 3 8 sharpLeaf26_60 sharpSub26_56_8
theorem sharpSub26_56_9_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 24, 0] ![40, 24, 32, 16] sharpSub26_56_9 := by
  change (![32, 16, 24, 0] : IV) (3 : I) ≤ 8 ∧ 8 ≤ (![40, 24, 32, 16] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 16, 24, 0] (Function.update ![40, 24, 32, 16] (3 : I) 8) sharpLeaf26_60 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 16, 24, 0] (3 : I) 8) ![40, 24, 32, 16] sharpSub26_56_8
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 24, 32, 16] : IV) (3 : I) 8 = ![40, 24, 32, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_60_ok
  · have eq : Function.update (![32, 16, 24, 0] : IV) (3 : I) 8 = ![32, 16, 24, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_56_8_ok

def sharpSub26_56_10 : GridTree := .split 2 24 sharpLeaf26_61 sharpSub26_56_9
theorem sharpSub26_56_10_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 16, 0] ![40, 24, 32, 16] sharpSub26_56_10 := by
  change (![32, 16, 16, 0] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![40, 24, 32, 16] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 16, 16, 0] (Function.update ![40, 24, 32, 16] (2 : I) 24) sharpLeaf26_61 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 16, 16, 0] (2 : I) 24) ![40, 24, 32, 16] sharpSub26_56_9
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 24, 32, 16] : IV) (2 : I) 24 = ![40, 24, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_61_ok
  · have eq : Function.update (![32, 16, 16, 0] : IV) (2 : I) 24 = ![32, 16, 24, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_56_9_ok

def sharpLeaf26_55 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_55_ok : tree19 sharpRay26 (1 : ℤ) ![32, 24, 16, 0] ![40, 32, 24, 8] sharpLeaf26_55 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 24, 16, 0] ![40, 32, 24, 8] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_54 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_54_ok : tree19 sharpRay26 (1 : ℤ) ![32, 24, 16, 8] ![36, 28, 24, 16] sharpLeaf26_54 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 24, 16, 8] ![36, 28, 24, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_53 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_53_ok : tree19 sharpRay26 (1 : ℤ) ![32, 28, 16, 8] ![36, 32, 20, 16] sharpLeaf26_53 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 28, 16, 8] ![36, 32, 20, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_52 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_52_ok : tree19 sharpRay26 (1 : ℤ) ![32, 28, 20, 8] ![36, 32, 24, 16] sharpLeaf26_52 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 28, 20, 8] ![36, 32, 24, 16] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_56_15 : GridTree := .split 2 20 sharpLeaf26_53 sharpLeaf26_52
theorem sharpSub26_56_15_ok : tree19 sharpRay26 (1 : ℤ) ![32, 28, 16, 8] ![36, 32, 24, 16] sharpSub26_56_15 := by
  change (![32, 28, 16, 8] : IV) (2 : I) ≤ 20 ∧ 20 ≤ (![36, 32, 24, 16] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 28, 16, 8] (Function.update ![36, 32, 24, 16] (2 : I) 20) sharpLeaf26_53 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 28, 16, 8] (2 : I) 20) ![36, 32, 24, 16] sharpLeaf26_52
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![36, 32, 24, 16] : IV) (2 : I) 20 = ![36, 32, 20, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_53_ok
  · have eq : Function.update (![32, 28, 16, 8] : IV) (2 : I) 20 = ![32, 28, 20, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_52_ok

def sharpSub26_56_16 : GridTree := .split 1 28 sharpLeaf26_54 sharpSub26_56_15
theorem sharpSub26_56_16_ok : tree19 sharpRay26 (1 : ℤ) ![32, 24, 16, 8] ![36, 32, 24, 16] sharpSub26_56_16 := by
  change (![32, 24, 16, 8] : IV) (1 : I) ≤ 28 ∧ 28 ≤ (![36, 32, 24, 16] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 24, 16, 8] (Function.update ![36, 32, 24, 16] (1 : I) 28) sharpLeaf26_54 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 24, 16, 8] (1 : I) 28) ![36, 32, 24, 16] sharpSub26_56_15
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![36, 32, 24, 16] : IV) (1 : I) 28 = ![36, 28, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_54_ok
  · have eq : Function.update (![32, 24, 16, 8] : IV) (1 : I) 28 = ![32, 28, 16, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_56_15_ok

def sharpLeaf26_51 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_51_ok : tree19 sharpRay26 (1 : ℤ) ![36, 24, 16, 8] ![40, 32, 24, 16] sharpLeaf26_51 := by
  change leaf19 sharpRay26 (1 : ℤ) ![36, 24, 16, 8] ![40, 32, 24, 16] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_56_18 : GridTree := .split 0 36 sharpSub26_56_16 sharpLeaf26_51
theorem sharpSub26_56_18_ok : tree19 sharpRay26 (1 : ℤ) ![32, 24, 16, 8] ![40, 32, 24, 16] sharpSub26_56_18 := by
  change (![32, 24, 16, 8] : IV) (0 : I) ≤ 36 ∧ 36 ≤ (![40, 32, 24, 16] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 24, 16, 8] (Function.update ![40, 32, 24, 16] (0 : I) 36) sharpSub26_56_16 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 24, 16, 8] (0 : I) 36) ![40, 32, 24, 16] sharpLeaf26_51
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 32, 24, 16] : IV) (0 : I) 36 = ![36, 32, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_56_16_ok
  · have eq : Function.update (![32, 24, 16, 8] : IV) (0 : I) 36 = ![36, 24, 16, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_51_ok

def sharpSub26_56_19 : GridTree := .split 3 8 sharpLeaf26_55 sharpSub26_56_18
theorem sharpSub26_56_19_ok : tree19 sharpRay26 (1 : ℤ) ![32, 24, 16, 0] ![40, 32, 24, 16] sharpSub26_56_19 := by
  change (![32, 24, 16, 0] : IV) (3 : I) ≤ 8 ∧ 8 ≤ (![40, 32, 24, 16] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 24, 16, 0] (Function.update ![40, 32, 24, 16] (3 : I) 8) sharpLeaf26_55 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 24, 16, 0] (3 : I) 8) ![40, 32, 24, 16] sharpSub26_56_18
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 32, 24, 16] : IV) (3 : I) 8 = ![40, 32, 24, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_55_ok
  · have eq : Function.update (![32, 24, 16, 0] : IV) (3 : I) 8 = ![32, 24, 16, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_56_18_ok

def sharpLeaf26_50 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_50_ok : tree19 sharpRay26 (1 : ℤ) ![32, 24, 24, 0] ![36, 32, 32, 8] sharpLeaf26_50 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 24, 24, 0] ![36, 32, 32, 8] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_49 : GridTree := .leaf (some (3 : M)) ![1, 1, 1, 0, 1, 1]
theorem sharpLeaf26_49_ok : tree19 sharpRay26 (1 : ℤ) ![36, 24, 24, 0] ![40, 32, 32, 8] sharpLeaf26_49 := by
  change leaf19 sharpRay26 (1 : ℤ) ![36, 24, 24, 0] ![40, 32, 32, 8] (some (3 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def sharpSub26_56_22 : GridTree := .split 0 36 sharpLeaf26_50 sharpLeaf26_49
theorem sharpSub26_56_22_ok : tree19 sharpRay26 (1 : ℤ) ![32, 24, 24, 0] ![40, 32, 32, 8] sharpSub26_56_22 := by
  change (![32, 24, 24, 0] : IV) (0 : I) ≤ 36 ∧ 36 ≤ (![40, 32, 32, 8] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 24, 24, 0] (Function.update ![40, 32, 32, 8] (0 : I) 36) sharpLeaf26_50 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 24, 24, 0] (0 : I) 36) ![40, 32, 32, 8] sharpLeaf26_49
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 32, 32, 8] : IV) (0 : I) 36 = ![36, 32, 32, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_50_ok
  · have eq : Function.update (![32, 24, 24, 0] : IV) (0 : I) 36 = ![36, 24, 24, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_49_ok

def sharpLeaf26_48 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_48_ok : tree19 sharpRay26 (1 : ℤ) ![32, 24, 24, 8] ![40, 32, 32, 16] sharpLeaf26_48 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 24, 24, 8] ![40, 32, 32, 16] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_56_24 : GridTree := .split 3 8 sharpSub26_56_22 sharpLeaf26_48
theorem sharpSub26_56_24_ok : tree19 sharpRay26 (1 : ℤ) ![32, 24, 24, 0] ![40, 32, 32, 16] sharpSub26_56_24 := by
  change (![32, 24, 24, 0] : IV) (3 : I) ≤ 8 ∧ 8 ≤ (![40, 32, 32, 16] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 24, 24, 0] (Function.update ![40, 32, 32, 16] (3 : I) 8) sharpSub26_56_22 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 24, 24, 0] (3 : I) 8) ![40, 32, 32, 16] sharpLeaf26_48
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 32, 32, 16] : IV) (3 : I) 8 = ![40, 32, 32, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_56_22_ok
  · have eq : Function.update (![32, 24, 24, 0] : IV) (3 : I) 8 = ![32, 24, 24, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_48_ok

def sharpSub26_56_25 : GridTree := .split 2 24 sharpSub26_56_19 sharpSub26_56_24
theorem sharpSub26_56_25_ok : tree19 sharpRay26 (1 : ℤ) ![32, 24, 16, 0] ![40, 32, 32, 16] sharpSub26_56_25 := by
  change (![32, 24, 16, 0] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![40, 32, 32, 16] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 24, 16, 0] (Function.update ![40, 32, 32, 16] (2 : I) 24) sharpSub26_56_19 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 24, 16, 0] (2 : I) 24) ![40, 32, 32, 16] sharpSub26_56_24
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 32, 32, 16] : IV) (2 : I) 24 = ![40, 32, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_56_19_ok
  · have eq : Function.update (![32, 24, 16, 0] : IV) (2 : I) 24 = ![32, 24, 24, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_56_24_ok

def sharpSub26_56_26 : GridTree := .split 1 24 sharpSub26_56_10 sharpSub26_56_25
theorem sharpSub26_56_26_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 16, 0] ![40, 32, 32, 16] sharpSub26_56_26 := by
  change (![32, 16, 16, 0] : IV) (1 : I) ≤ 24 ∧ 24 ≤ (![40, 32, 32, 16] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 16, 16, 0] (Function.update ![40, 32, 32, 16] (1 : I) 24) sharpSub26_56_10 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 16, 16, 0] (1 : I) 24) ![40, 32, 32, 16] sharpSub26_56_25
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 32, 32, 16] : IV) (1 : I) 24 = ![40, 24, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_56_10_ok
  · have eq : Function.update (![32, 16, 16, 0] : IV) (1 : I) 24 = ![32, 24, 16, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_56_25_ok

end MathProofs.ConcaveCoverage.Box
