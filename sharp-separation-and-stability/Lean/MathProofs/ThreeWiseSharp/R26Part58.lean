import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_46 : GridTree := .leaf (some (15 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_46_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 16, 16] ![36, 20, 24, 24] sharpLeaf26_46 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 16, 16, 16] ![36, 20, 24, 24] (some (15 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_45 : GridTree := .leaf (some (15 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_45_ok : tree19 sharpRay26 (1 : ℤ) ![32, 20, 16, 16] ![36, 24, 20, 24] sharpLeaf26_45 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 20, 16, 16] ![36, 24, 20, 24] (some (15 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_44 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_44_ok : tree19 sharpRay26 (1 : ℤ) ![32, 20, 20, 16] ![36, 24, 24, 24] sharpLeaf26_44 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 20, 20, 16] ![36, 24, 24, 24] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_58_3 : GridTree := .split 2 20 sharpLeaf26_45 sharpLeaf26_44
theorem sharpSub26_58_3_ok : tree19 sharpRay26 (1 : ℤ) ![32, 20, 16, 16] ![36, 24, 24, 24] sharpSub26_58_3 := by
  change (![32, 20, 16, 16] : IV) (2 : I) ≤ 20 ∧ 20 ≤ (![36, 24, 24, 24] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 20, 16, 16] (Function.update ![36, 24, 24, 24] (2 : I) 20) sharpLeaf26_45 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 20, 16, 16] (2 : I) 20) ![36, 24, 24, 24] sharpLeaf26_44
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![36, 24, 24, 24] : IV) (2 : I) 20 = ![36, 24, 20, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_45_ok
  · have eq : Function.update (![32, 20, 16, 16] : IV) (2 : I) 20 = ![32, 20, 20, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_44_ok

def sharpSub26_58_4 : GridTree := .split 1 20 sharpLeaf26_46 sharpSub26_58_3
theorem sharpSub26_58_4_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 16, 16] ![36, 24, 24, 24] sharpSub26_58_4 := by
  change (![32, 16, 16, 16] : IV) (1 : I) ≤ 20 ∧ 20 ≤ (![36, 24, 24, 24] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 16, 16, 16] (Function.update ![36, 24, 24, 24] (1 : I) 20) sharpLeaf26_46 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 16, 16, 16] (1 : I) 20) ![36, 24, 24, 24] sharpSub26_58_3
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![36, 24, 24, 24] : IV) (1 : I) 20 = ![36, 20, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_46_ok
  · have eq : Function.update (![32, 16, 16, 16] : IV) (1 : I) 20 = ![32, 20, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_58_3_ok

def sharpLeaf26_43 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_43_ok : tree19 sharpRay26 (1 : ℤ) ![36, 16, 16, 16] ![40, 24, 24, 24] sharpLeaf26_43 := by
  change leaf19 sharpRay26 (1 : ℤ) ![36, 16, 16, 16] ![40, 24, 24, 24] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_58_6 : GridTree := .split 0 36 sharpSub26_58_4 sharpLeaf26_43
theorem sharpSub26_58_6_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 16, 16] ![40, 24, 24, 24] sharpSub26_58_6 := by
  change (![32, 16, 16, 16] : IV) (0 : I) ≤ 36 ∧ 36 ≤ (![40, 24, 24, 24] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 16, 16, 16] (Function.update ![40, 24, 24, 24] (0 : I) 36) sharpSub26_58_4 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 16, 16, 16] (0 : I) 36) ![40, 24, 24, 24] sharpLeaf26_43
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 24, 24, 24] : IV) (0 : I) 36 = ![36, 24, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_58_4_ok
  · have eq : Function.update (![32, 16, 16, 16] : IV) (0 : I) 36 = ![36, 16, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_43_ok

def sharpLeaf26_42 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_42_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 16, 24] ![40, 24, 24, 32] sharpLeaf26_42 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 16, 16, 24] ![40, 24, 24, 32] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_58_8 : GridTree := .split 3 24 sharpSub26_58_6 sharpLeaf26_42
theorem sharpSub26_58_8_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 16, 16] ![40, 24, 24, 32] sharpSub26_58_8 := by
  change (![32, 16, 16, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![40, 24, 24, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 16, 16, 16] (Function.update ![40, 24, 24, 32] (3 : I) 24) sharpSub26_58_6 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 16, 16, 16] (3 : I) 24) ![40, 24, 24, 32] sharpLeaf26_42
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 24, 24, 32] : IV) (3 : I) 24 = ![40, 24, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_58_6_ok
  · have eq : Function.update (![32, 16, 16, 16] : IV) (3 : I) 24 = ![32, 16, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_42_ok

def sharpLeaf26_41 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_41_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 24, 16] ![40, 24, 32, 32] sharpLeaf26_41 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 16, 24, 16] ![40, 24, 32, 32] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_58_10 : GridTree := .split 2 24 sharpSub26_58_8 sharpLeaf26_41
theorem sharpSub26_58_10_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 16, 16] ![40, 24, 32, 32] sharpSub26_58_10 := by
  change (![32, 16, 16, 16] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![40, 24, 32, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 16, 16, 16] (Function.update ![40, 24, 32, 32] (2 : I) 24) sharpSub26_58_8 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 16, 16, 16] (2 : I) 24) ![40, 24, 32, 32] sharpLeaf26_41
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 24, 32, 32] : IV) (2 : I) 24 = ![40, 24, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_58_8_ok
  · have eq : Function.update (![32, 16, 16, 16] : IV) (2 : I) 24 = ![32, 16, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_41_ok

def sharpLeaf26_40 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_40_ok : tree19 sharpRay26 (1 : ℤ) ![32, 24, 16, 16] ![40, 32, 32, 32] sharpLeaf26_40 := by
  change leaf19 sharpRay26 (1 : ℤ) ![32, 24, 16, 16] ![40, 32, 32, 32] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_58_12 : GridTree := .split 1 24 sharpSub26_58_10 sharpLeaf26_40
theorem sharpSub26_58_12_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 16, 16] ![40, 32, 32, 32] sharpSub26_58_12 := by
  change (![32, 16, 16, 16] : IV) (1 : I) ≤ 24 ∧ 24 ≤ (![40, 32, 32, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 16, 16, 16] (Function.update ![40, 32, 32, 32] (1 : I) 24) sharpSub26_58_10 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 16, 16, 16] (1 : I) 24) ![40, 32, 32, 32] sharpLeaf26_40
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 32, 32, 32] : IV) (1 : I) 24 = ![40, 24, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_58_10_ok
  · have eq : Function.update (![32, 16, 16, 16] : IV) (1 : I) 24 = ![32, 24, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_40_ok

def sharpLeaf26_39 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_39_ok : tree19 sharpRay26 (1 : ℤ) ![40, 16, 16, 16] ![48, 32, 32, 32] sharpLeaf26_39 := by
  change leaf19 sharpRay26 (1 : ℤ) ![40, 16, 16, 16] ![48, 32, 32, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_58_14 : GridTree := .split 0 40 sharpSub26_58_12 sharpLeaf26_39
theorem sharpSub26_58_14_ok : tree19 sharpRay26 (1 : ℤ) ![32, 16, 16, 16] ![48, 32, 32, 32] sharpSub26_58_14 := by
  change (![32, 16, 16, 16] : IV) (0 : I) ≤ 40 ∧ 40 ≤ (![48, 32, 32, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![32, 16, 16, 16] (Function.update ![48, 32, 32, 32] (0 : I) 40) sharpSub26_58_12 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![32, 16, 16, 16] (0 : I) 40) ![48, 32, 32, 32] sharpLeaf26_39
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 32, 32] : IV) (0 : I) 40 = ![40, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_58_12_ok
  · have eq : Function.update (![32, 16, 16, 16] : IV) (0 : I) 40 = ![40, 16, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_39_ok

end MathProofs.ConcaveCoverage.Box
