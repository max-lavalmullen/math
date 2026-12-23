import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_93 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_93_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 16, 16] ![40, 8, 24, 32] sharpLeaf26_93 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 0, 16, 16] ![40, 8, 24, 32] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_92 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_92_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 24, 16] ![40, 8, 32, 24] sharpLeaf26_92 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 0, 24, 16] ![40, 8, 32, 24] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_91 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_91_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 24, 24] ![36, 8, 32, 32] sharpLeaf26_91 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 0, 24, 24] ![36, 8, 32, 32] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_90 : GridTree := .leaf (some (5 : M)) ![1, 1, 1, 1, 0, 1]
theorem sharpLeaf26_90_ok : tree19 sharpRay26 (1 : ℤ) ![36, 0, 24, 24] ![40, 8, 32, 32] sharpLeaf26_90 := by
  change leaf19 sharpRay26 (1 : ℤ) ![36, 0, 24, 24] ![40, 8, 32, 32] (some (5 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def sharpSub26_51_4 : GridTree := .split 0 36 sharpLeaf26_91 sharpLeaf26_90
theorem sharpSub26_51_4_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 24, 24] ![40, 8, 32, 32] sharpSub26_51_4 := by
  change (![32, 0, 24, 24] : IV) (0 : I) ≤ 36 ∧ 36 ≤ (![40, 8, 32, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 0, 24, 24] (Function.update ![40, 8, 32, 32] (0 : I) 36) sharpLeaf26_91 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 0, 24, 24] (0 : I) 36) ![40, 8, 32, 32] sharpLeaf26_90
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 8, 32, 32] : IV) (0 : I) 36 = ![36, 8, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_91_ok
  · have eq : Function.update (![32, 0, 24, 24] : IV) (0 : I) 36 = ![36, 0, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_90_ok

def sharpSub26_51_5 : GridTree := .split 3 24 sharpLeaf26_92 sharpSub26_51_4
theorem sharpSub26_51_5_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 24, 16] ![40, 8, 32, 32] sharpSub26_51_5 := by
  change (![32, 0, 24, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![40, 8, 32, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 0, 24, 16] (Function.update ![40, 8, 32, 32] (3 : I) 24) sharpLeaf26_92 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 0, 24, 16] (3 : I) 24) ![40, 8, 32, 32] sharpSub26_51_4
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 8, 32, 32] : IV) (3 : I) 24 = ![40, 8, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_92_ok
  · have eq : Function.update (![32, 0, 24, 16] : IV) (3 : I) 24 = ![32, 0, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_51_4_ok

def sharpSub26_51_6 : GridTree := .split 2 24 sharpLeaf26_93 sharpSub26_51_5
theorem sharpSub26_51_6_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 16, 16] ![40, 8, 32, 32] sharpSub26_51_6 := by
  change (![32, 0, 16, 16] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![40, 8, 32, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 0, 16, 16] (Function.update ![40, 8, 32, 32] (2 : I) 24) sharpLeaf26_93 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 0, 16, 16] (2 : I) 24) ![40, 8, 32, 32] sharpSub26_51_5
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 8, 32, 32] : IV) (2 : I) 24 = ![40, 8, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_93_ok
  · have eq : Function.update (![32, 0, 16, 16] : IV) (2 : I) 24 = ![32, 0, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_51_5_ok

def sharpLeaf26_89 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_89_ok : tree19 sharpRay26 (1 : ℤ) ![32, 8, 16, 16] ![40, 16, 24, 24] sharpLeaf26_89 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 8, 16, 16] ![40, 16, 24, 24] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_88 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_88_ok : tree19 sharpRay26 (1 : ℤ) ![32, 8, 16, 24] ![36, 12, 24, 32] sharpLeaf26_88 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 8, 16, 24] ![36, 12, 24, 32] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_87 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_87_ok : tree19 sharpRay26 (1 : ℤ) ![32, 12, 16, 24] ![36, 16, 20, 32] sharpLeaf26_87 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 12, 16, 24] ![36, 16, 20, 32] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_86 : GridTree := .leaf (some (6 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_86_ok : tree19 sharpRay26 (1 : ℤ) ![32, 12, 20, 24] ![36, 16, 24, 32] sharpLeaf26_86 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 12, 20, 24] ![36, 16, 24, 32] (some (6 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_51_11 : GridTree := .split 2 20 sharpLeaf26_87 sharpLeaf26_86
theorem sharpSub26_51_11_ok : tree19 sharpRay26 (1 : ℤ) ![32, 12, 16, 24] ![36, 16, 24, 32] sharpSub26_51_11 := by
  change (![32, 12, 16, 24] : IV) (2 : I) ≤ 20 ∧ 20 ≤ (![36, 16, 24, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 12, 16, 24] (Function.update ![36, 16, 24, 32] (2 : I) 20) sharpLeaf26_87 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 12, 16, 24] (2 : I) 20) ![36, 16, 24, 32] sharpLeaf26_86
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![36, 16, 24, 32] : IV) (2 : I) 20 = ![36, 16, 20, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_87_ok
  · have eq : Function.update (![32, 12, 16, 24] : IV) (2 : I) 20 = ![32, 12, 20, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_86_ok

def sharpSub26_51_12 : GridTree := .split 1 12 sharpLeaf26_88 sharpSub26_51_11
theorem sharpSub26_51_12_ok : tree19 sharpRay26 (1 : ℤ) ![32, 8, 16, 24] ![36, 16, 24, 32] sharpSub26_51_12 := by
  change (![32, 8, 16, 24] : IV) (1 : I) ≤ 12 ∧ 12 ≤ (![36, 16, 24, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 8, 16, 24] (Function.update ![36, 16, 24, 32] (1 : I) 12) sharpLeaf26_88 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 8, 16, 24] (1 : I) 12) ![36, 16, 24, 32] sharpSub26_51_11
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![36, 16, 24, 32] : IV) (1 : I) 12 = ![36, 12, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_88_ok
  · have eq : Function.update (![32, 8, 16, 24] : IV) (1 : I) 12 = ![32, 12, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_51_11_ok

def sharpLeaf26_85 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_85_ok : tree19 sharpRay26 (1 : ℤ) ![36, 8, 16, 24] ![40, 16, 24, 32] sharpLeaf26_85 := by
  change leaf19 sharpRay26 (1 : ℤ) ![36, 8, 16, 24] ![40, 16, 24, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_51_14 : GridTree := .split 0 36 sharpSub26_51_12 sharpLeaf26_85
theorem sharpSub26_51_14_ok : tree19 sharpRay26 (1 : ℤ) ![32, 8, 16, 24] ![40, 16, 24, 32] sharpSub26_51_14 := by
  change (![32, 8, 16, 24] : IV) (0 : I) ≤ 36 ∧ 36 ≤ (![40, 16, 24, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 8, 16, 24] (Function.update ![40, 16, 24, 32] (0 : I) 36) sharpSub26_51_12 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 8, 16, 24] (0 : I) 36) ![40, 16, 24, 32] sharpLeaf26_85
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 16, 24, 32] : IV) (0 : I) 36 = ![36, 16, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_51_12_ok
  · have eq : Function.update (![32, 8, 16, 24] : IV) (0 : I) 36 = ![36, 8, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_85_ok

def sharpSub26_51_15 : GridTree := .split 3 24 sharpLeaf26_89 sharpSub26_51_14
theorem sharpSub26_51_15_ok : tree19 sharpRay26 (1 : ℤ) ![32, 8, 16, 16] ![40, 16, 24, 32] sharpSub26_51_15 := by
  change (![32, 8, 16, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![40, 16, 24, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 8, 16, 16] (Function.update ![40, 16, 24, 32] (3 : I) 24) sharpLeaf26_89 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 8, 16, 16] (3 : I) 24) ![40, 16, 24, 32] sharpSub26_51_14
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 16, 24, 32] : IV) (3 : I) 24 = ![40, 16, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_89_ok
  · have eq : Function.update (![32, 8, 16, 16] : IV) (3 : I) 24 = ![32, 8, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_51_14_ok

def sharpLeaf26_84 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_84_ok : tree19 sharpRay26 (1 : ℤ) ![32, 8, 24, 16] ![36, 12, 32, 24] sharpLeaf26_84 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 8, 24, 16] ![36, 12, 32, 24] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_83 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_83_ok : tree19 sharpRay26 (1 : ℤ) ![32, 12, 24, 16] ![36, 16, 28, 24] sharpLeaf26_83 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 12, 24, 16] ![36, 16, 28, 24] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_82 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_82_ok : tree19 sharpRay26 (1 : ℤ) ![32, 12, 28, 16] ![36, 16, 32, 24] sharpLeaf26_82 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 12, 28, 16] ![36, 16, 32, 24] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_51_19 : GridTree := .split 2 28 sharpLeaf26_83 sharpLeaf26_82
theorem sharpSub26_51_19_ok : tree19 sharpRay26 (1 : ℤ) ![32, 12, 24, 16] ![36, 16, 32, 24] sharpSub26_51_19 := by
  change (![32, 12, 24, 16] : IV) (2 : I) ≤ 28 ∧ 28 ≤ (![36, 16, 32, 24] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 12, 24, 16] (Function.update ![36, 16, 32, 24] (2 : I) 28) sharpLeaf26_83 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 12, 24, 16] (2 : I) 28) ![36, 16, 32, 24] sharpLeaf26_82
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![36, 16, 32, 24] : IV) (2 : I) 28 = ![36, 16, 28, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_83_ok
  · have eq : Function.update (![32, 12, 24, 16] : IV) (2 : I) 28 = ![32, 12, 28, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_82_ok

def sharpSub26_51_20 : GridTree := .split 1 12 sharpLeaf26_84 sharpSub26_51_19
theorem sharpSub26_51_20_ok : tree19 sharpRay26 (1 : ℤ) ![32, 8, 24, 16] ![36, 16, 32, 24] sharpSub26_51_20 := by
  change (![32, 8, 24, 16] : IV) (1 : I) ≤ 12 ∧ 12 ≤ (![36, 16, 32, 24] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 8, 24, 16] (Function.update ![36, 16, 32, 24] (1 : I) 12) sharpLeaf26_84 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 8, 24, 16] (1 : I) 12) ![36, 16, 32, 24] sharpSub26_51_19
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![36, 16, 32, 24] : IV) (1 : I) 12 = ![36, 12, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_84_ok
  · have eq : Function.update (![32, 8, 24, 16] : IV) (1 : I) 12 = ![32, 12, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_51_19_ok

def sharpLeaf26_81 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_81_ok : tree19 sharpRay26 (1 : ℤ) ![36, 8, 24, 16] ![40, 16, 32, 24] sharpLeaf26_81 := by
  change leaf19 sharpRay26 (1 : ℤ) ![36, 8, 24, 16] ![40, 16, 32, 24] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_51_22 : GridTree := .split 0 36 sharpSub26_51_20 sharpLeaf26_81
theorem sharpSub26_51_22_ok : tree19 sharpRay26 (1 : ℤ) ![32, 8, 24, 16] ![40, 16, 32, 24] sharpSub26_51_22 := by
  change (![32, 8, 24, 16] : IV) (0 : I) ≤ 36 ∧ 36 ≤ (![40, 16, 32, 24] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 8, 24, 16] (Function.update ![40, 16, 32, 24] (0 : I) 36) sharpSub26_51_20 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 8, 24, 16] (0 : I) 36) ![40, 16, 32, 24] sharpLeaf26_81
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 16, 32, 24] : IV) (0 : I) 36 = ![36, 16, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_51_20_ok
  · have eq : Function.update (![32, 8, 24, 16] : IV) (0 : I) 36 = ![36, 8, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_81_ok

def sharpLeaf26_80 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_80_ok : tree19 sharpRay26 (1 : ℤ) ![32, 8, 24, 24] ![40, 16, 32, 32] sharpLeaf26_80 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 8, 24, 24] ![40, 16, 32, 32] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_51_24 : GridTree := .split 3 24 sharpSub26_51_22 sharpLeaf26_80
theorem sharpSub26_51_24_ok : tree19 sharpRay26 (1 : ℤ) ![32, 8, 24, 16] ![40, 16, 32, 32] sharpSub26_51_24 := by
  change (![32, 8, 24, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![40, 16, 32, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 8, 24, 16] (Function.update ![40, 16, 32, 32] (3 : I) 24) sharpSub26_51_22 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 8, 24, 16] (3 : I) 24) ![40, 16, 32, 32] sharpLeaf26_80
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 16, 32, 32] : IV) (3 : I) 24 = ![40, 16, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_51_22_ok
  · have eq : Function.update (![32, 8, 24, 16] : IV) (3 : I) 24 = ![32, 8, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_80_ok

def sharpSub26_51_25 : GridTree := .split 2 24 sharpSub26_51_15 sharpSub26_51_24
theorem sharpSub26_51_25_ok : tree19 sharpRay26 (1 : ℤ) ![32, 8, 16, 16] ![40, 16, 32, 32] sharpSub26_51_25 := by
  change (![32, 8, 16, 16] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![40, 16, 32, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 8, 16, 16] (Function.update ![40, 16, 32, 32] (2 : I) 24) sharpSub26_51_15 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 8, 16, 16] (2 : I) 24) ![40, 16, 32, 32] sharpSub26_51_24
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 16, 32, 32] : IV) (2 : I) 24 = ![40, 16, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_51_15_ok
  · have eq : Function.update (![32, 8, 16, 16] : IV) (2 : I) 24 = ![32, 8, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_51_24_ok

def sharpSub26_51_26 : GridTree := .split 1 8 sharpSub26_51_6 sharpSub26_51_25
theorem sharpSub26_51_26_ok : tree19 sharpRay26 (1 : ℤ) ![32, 0, 16, 16] ![40, 16, 32, 32] sharpSub26_51_26 := by
  change (![32, 0, 16, 16] : IV) (1 : I) ≤ 8 ∧ 8 ≤ (![40, 16, 32, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 0, 16, 16] (Function.update ![40, 16, 32, 32] (1 : I) 8) sharpSub26_51_6 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 0, 16, 16] (1 : I) 8) ![40, 16, 32, 32] sharpSub26_51_25
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 16, 32, 32] : IV) (1 : I) 8 = ![40, 8, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_51_6_ok
  · have eq : Function.update (![32, 0, 16, 16] : IV) (1 : I) 8 = ![32, 8, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_51_25_ok

end MathProofs.ConcaveCoverage.Box
