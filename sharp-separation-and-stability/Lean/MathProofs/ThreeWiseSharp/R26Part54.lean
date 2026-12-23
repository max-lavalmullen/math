import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_76 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_76_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 0, 16] ![40, 24, 8, 32] sharpLeaf26_76 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 16, 0, 16] ![40, 24, 8, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_75 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_75_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 8, 16] ![40, 24, 16, 24] sharpLeaf26_75 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 16, 8, 16] ![40, 24, 16, 24] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_74 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_74_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 8, 24] ![36, 20, 16, 32] sharpLeaf26_74 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 16, 8, 24] ![36, 20, 16, 32] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_73 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_73_ok : tree19 sharpRay26 (1 : ℤ) ![32, 20, 8, 24] ![36, 24, 12, 32] sharpLeaf26_73 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 20, 8, 24] ![36, 24, 12, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_72 : GridTree := .leaf (some (6 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_72_ok : tree19 sharpRay26 (1 : ℤ) ![32, 20, 12, 24] ![36, 24, 16, 32] sharpLeaf26_72 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 20, 12, 24] ![36, 24, 16, 32] (some (6 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_54_5 : GridTree := .split 2 12 sharpLeaf26_73 sharpLeaf26_72
theorem sharpSub26_54_5_ok : tree19 sharpRay26 (1 : ℤ) ![32, 20, 8, 24] ![36, 24, 16, 32] sharpSub26_54_5 := by
  change (![32, 20, 8, 24] : IV) (2 : I) ≤ 12 ∧ 12 ≤ (![36, 24, 16, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 20, 8, 24] (Function.update ![36, 24, 16, 32] (2 : I) 12) sharpLeaf26_73 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 20, 8, 24] (2 : I) 12) ![36, 24, 16, 32] sharpLeaf26_72
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![36, 24, 16, 32] : IV) (2 : I) 12 = ![36, 24, 12, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_73_ok
  · have eq : Function.update (![32, 20, 8, 24] : IV) (2 : I) 12 = ![32, 20, 12, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_72_ok

def sharpSub26_54_6 : GridTree := .split 1 20 sharpLeaf26_74 sharpSub26_54_5
theorem sharpSub26_54_6_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 8, 24] ![36, 24, 16, 32] sharpSub26_54_6 := by
  change (![32, 16, 8, 24] : IV) (1 : I) ≤ 20 ∧ 20 ≤ (![36, 24, 16, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 16, 8, 24] (Function.update ![36, 24, 16, 32] (1 : I) 20) sharpLeaf26_74 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 16, 8, 24] (1 : I) 20) ![36, 24, 16, 32] sharpSub26_54_5
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![36, 24, 16, 32] : IV) (1 : I) 20 = ![36, 20, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_74_ok
  · have eq : Function.update (![32, 16, 8, 24] : IV) (1 : I) 20 = ![32, 20, 8, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_54_5_ok

def sharpLeaf26_71 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_71_ok : tree19 sharpRay26 (1 : ℤ) ![36, 16, 8, 24] ![40, 24, 16, 32] sharpLeaf26_71 := by
  change leaf19 sharpRay26 (1 : ℤ) ![36, 16, 8, 24] ![40, 24, 16, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_54_8 : GridTree := .split 0 36 sharpSub26_54_6 sharpLeaf26_71
theorem sharpSub26_54_8_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 8, 24] ![40, 24, 16, 32] sharpSub26_54_8 := by
  change (![32, 16, 8, 24] : IV) (0 : I) ≤ 36 ∧ 36 ≤ (![40, 24, 16, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 16, 8, 24] (Function.update ![40, 24, 16, 32] (0 : I) 36) sharpSub26_54_6 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 16, 8, 24] (0 : I) 36) ![40, 24, 16, 32] sharpLeaf26_71
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 24, 16, 32] : IV) (0 : I) 36 = ![36, 24, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_54_6_ok
  · have eq : Function.update (![32, 16, 8, 24] : IV) (0 : I) 36 = ![36, 16, 8, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_71_ok

def sharpSub26_54_9 : GridTree := .split 3 24 sharpLeaf26_75 sharpSub26_54_8
theorem sharpSub26_54_9_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 8, 16] ![40, 24, 16, 32] sharpSub26_54_9 := by
  change (![32, 16, 8, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![40, 24, 16, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 16, 8, 16] (Function.update ![40, 24, 16, 32] (3 : I) 24) sharpLeaf26_75 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 16, 8, 16] (3 : I) 24) ![40, 24, 16, 32] sharpSub26_54_8
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 24, 16, 32] : IV) (3 : I) 24 = ![40, 24, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_75_ok
  · have eq : Function.update (![32, 16, 8, 16] : IV) (3 : I) 24 = ![32, 16, 8, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_54_8_ok

def sharpSub26_54_10 : GridTree := .split 2 8 sharpLeaf26_76 sharpSub26_54_9
theorem sharpSub26_54_10_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 0, 16] ![40, 24, 16, 32] sharpSub26_54_10 := by
  change (![32, 16, 0, 16] : IV) (2 : I) ≤ 8 ∧ 8 ≤ (![40, 24, 16, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 16, 0, 16] (Function.update ![40, 24, 16, 32] (2 : I) 8) sharpLeaf26_76 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 16, 0, 16] (2 : I) 8) ![40, 24, 16, 32] sharpSub26_54_9
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 24, 16, 32] : IV) (2 : I) 8 = ![40, 24, 8, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_76_ok
  · have eq : Function.update (![32, 16, 0, 16] : IV) (2 : I) 8 = ![32, 16, 8, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_54_9_ok

def sharpLeaf26_70 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_70_ok : tree19 sharpRay26 (1 : ℤ) ![32, 24, 0, 16] ![40, 32, 8, 24] sharpLeaf26_70 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 24, 0, 16] ![40, 32, 8, 24] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_69 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_69_ok : tree19 sharpRay26 (1 : ℤ) ![32, 24, 0, 24] ![36, 32, 8, 32] sharpLeaf26_69 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 24, 0, 24] ![36, 32, 8, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_68 : GridTree := .leaf (some (3 : M)) ![1, 1, 1, 1, 0, 1]
theorem sharpLeaf26_68_ok : tree19 sharpRay26 (1 : ℤ) ![36, 24, 0, 24] ![40, 32, 8, 32] sharpLeaf26_68 := by
  change leaf19 sharpRay26 (1 : ℤ) ![36, 24, 0, 24] ![40, 32, 8, 32] (some (3 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def sharpSub26_54_14 : GridTree := .split 0 36 sharpLeaf26_69 sharpLeaf26_68
theorem sharpSub26_54_14_ok : tree19 sharpRay26 (1 : ℤ) ![32, 24, 0, 24] ![40, 32, 8, 32] sharpSub26_54_14 := by
  change (![32, 24, 0, 24] : IV) (0 : I) ≤ 36 ∧ 36 ≤ (![40, 32, 8, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 24, 0, 24] (Function.update ![40, 32, 8, 32] (0 : I) 36) sharpLeaf26_69 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 24, 0, 24] (0 : I) 36) ![40, 32, 8, 32] sharpLeaf26_68
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 32, 8, 32] : IV) (0 : I) 36 = ![36, 32, 8, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_69_ok
  · have eq : Function.update (![32, 24, 0, 24] : IV) (0 : I) 36 = ![36, 24, 0, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_68_ok

def sharpSub26_54_15 : GridTree := .split 3 24 sharpLeaf26_70 sharpSub26_54_14
theorem sharpSub26_54_15_ok : tree19 sharpRay26 (1 : ℤ) ![32, 24, 0, 16] ![40, 32, 8, 32] sharpSub26_54_15 := by
  change (![32, 24, 0, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![40, 32, 8, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 24, 0, 16] (Function.update ![40, 32, 8, 32] (3 : I) 24) sharpLeaf26_70 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 24, 0, 16] (3 : I) 24) ![40, 32, 8, 32] sharpSub26_54_14
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 32, 8, 32] : IV) (3 : I) 24 = ![40, 32, 8, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_70_ok
  · have eq : Function.update (![32, 24, 0, 16] : IV) (3 : I) 24 = ![32, 24, 0, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_54_14_ok

def sharpLeaf26_67 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_67_ok : tree19 sharpRay26 (1 : ℤ) ![32, 24, 8, 16] ![36, 28, 16, 24] sharpLeaf26_67 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 24, 8, 16] ![36, 28, 16, 24] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_66 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_66_ok : tree19 sharpRay26 (1 : ℤ) ![32, 28, 8, 16] ![36, 32, 12, 24] sharpLeaf26_66 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 28, 8, 16] ![36, 32, 12, 24] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_65 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_65_ok : tree19 sharpRay26 (1 : ℤ) ![32, 28, 12, 16] ![36, 32, 16, 24] sharpLeaf26_65 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 28, 12, 16] ![36, 32, 16, 24] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_54_19 : GridTree := .split 2 12 sharpLeaf26_66 sharpLeaf26_65
theorem sharpSub26_54_19_ok : tree19 sharpRay26 (1 : ℤ) ![32, 28, 8, 16] ![36, 32, 16, 24] sharpSub26_54_19 := by
  change (![32, 28, 8, 16] : IV) (2 : I) ≤ 12 ∧ 12 ≤ (![36, 32, 16, 24] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 28, 8, 16] (Function.update ![36, 32, 16, 24] (2 : I) 12) sharpLeaf26_66 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 28, 8, 16] (2 : I) 12) ![36, 32, 16, 24] sharpLeaf26_65
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![36, 32, 16, 24] : IV) (2 : I) 12 = ![36, 32, 12, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_66_ok
  · have eq : Function.update (![32, 28, 8, 16] : IV) (2 : I) 12 = ![32, 28, 12, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_65_ok

def sharpSub26_54_20 : GridTree := .split 1 28 sharpLeaf26_67 sharpSub26_54_19
theorem sharpSub26_54_20_ok : tree19 sharpRay26 (1 : ℤ) ![32, 24, 8, 16] ![36, 32, 16, 24] sharpSub26_54_20 := by
  change (![32, 24, 8, 16] : IV) (1 : I) ≤ 28 ∧ 28 ≤ (![36, 32, 16, 24] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 24, 8, 16] (Function.update ![36, 32, 16, 24] (1 : I) 28) sharpLeaf26_67 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 24, 8, 16] (1 : I) 28) ![36, 32, 16, 24] sharpSub26_54_19
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![36, 32, 16, 24] : IV) (1 : I) 28 = ![36, 28, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_67_ok
  · have eq : Function.update (![32, 24, 8, 16] : IV) (1 : I) 28 = ![32, 28, 8, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_54_19_ok

def sharpLeaf26_64 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_64_ok : tree19 sharpRay26 (1 : ℤ) ![36, 24, 8, 16] ![40, 32, 16, 24] sharpLeaf26_64 := by
  change leaf19 sharpRay26 (1 : ℤ) ![36, 24, 8, 16] ![40, 32, 16, 24] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_54_22 : GridTree := .split 0 36 sharpSub26_54_20 sharpLeaf26_64
theorem sharpSub26_54_22_ok : tree19 sharpRay26 (1 : ℤ) ![32, 24, 8, 16] ![40, 32, 16, 24] sharpSub26_54_22 := by
  change (![32, 24, 8, 16] : IV) (0 : I) ≤ 36 ∧ 36 ≤ (![40, 32, 16, 24] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 24, 8, 16] (Function.update ![40, 32, 16, 24] (0 : I) 36) sharpSub26_54_20 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 24, 8, 16] (0 : I) 36) ![40, 32, 16, 24] sharpLeaf26_64
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 32, 16, 24] : IV) (0 : I) 36 = ![36, 32, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_54_20_ok
  · have eq : Function.update (![32, 24, 8, 16] : IV) (0 : I) 36 = ![36, 24, 8, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_64_ok

def sharpLeaf26_63 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_63_ok : tree19 sharpRay26 (1 : ℤ) ![32, 24, 8, 24] ![40, 32, 16, 32] sharpLeaf26_63 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 24, 8, 24] ![40, 32, 16, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_54_24 : GridTree := .split 3 24 sharpSub26_54_22 sharpLeaf26_63
theorem sharpSub26_54_24_ok : tree19 sharpRay26 (1 : ℤ) ![32, 24, 8, 16] ![40, 32, 16, 32] sharpSub26_54_24 := by
  change (![32, 24, 8, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![40, 32, 16, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 24, 8, 16] (Function.update ![40, 32, 16, 32] (3 : I) 24) sharpSub26_54_22 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 24, 8, 16] (3 : I) 24) ![40, 32, 16, 32] sharpLeaf26_63
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 32, 16, 32] : IV) (3 : I) 24 = ![40, 32, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_54_22_ok
  · have eq : Function.update (![32, 24, 8, 16] : IV) (3 : I) 24 = ![32, 24, 8, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_63_ok

def sharpSub26_54_25 : GridTree := .split 2 8 sharpSub26_54_15 sharpSub26_54_24
theorem sharpSub26_54_25_ok : tree19 sharpRay26 (1 : ℤ) ![32, 24, 0, 16] ![40, 32, 16, 32] sharpSub26_54_25 := by
  change (![32, 24, 0, 16] : IV) (2 : I) ≤ 8 ∧ 8 ≤ (![40, 32, 16, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 24, 0, 16] (Function.update ![40, 32, 16, 32] (2 : I) 8) sharpSub26_54_15 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 24, 0, 16] (2 : I) 8) ![40, 32, 16, 32] sharpSub26_54_24
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 32, 16, 32] : IV) (2 : I) 8 = ![40, 32, 8, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_54_15_ok
  · have eq : Function.update (![32, 24, 0, 16] : IV) (2 : I) 8 = ![32, 24, 8, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_54_24_ok

def sharpSub26_54_26 : GridTree := .split 1 24 sharpSub26_54_10 sharpSub26_54_25
theorem sharpSub26_54_26_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 0, 16] ![40, 32, 16, 32] sharpSub26_54_26 := by
  change (![32, 16, 0, 16] : IV) (1 : I) ≤ 24 ∧ 24 ≤ (![40, 32, 16, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 16, 0, 16] (Function.update ![40, 32, 16, 32] (1 : I) 24) sharpSub26_54_10 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 16, 0, 16] (1 : I) 24) ![40, 32, 16, 32] sharpSub26_54_25
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 32, 16, 32] : IV) (1 : I) 24 = ![40, 24, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_54_10_ok
  · have eq : Function.update (![32, 16, 0, 16] : IV) (1 : I) 24 = ![32, 24, 0, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_54_25_ok

end MathProofs.ConcaveCoverage.Box
