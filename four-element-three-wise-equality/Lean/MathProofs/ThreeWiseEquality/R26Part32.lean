import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_70 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_70_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 0, 0] ![40, 32, 16, 16] isoLeaf26_70 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 16, 0, 0] ![40, 32, 16, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_69 : GridTree := .leaf (some (3 : M)) ![1, 1, 0, 1, 1, 1]
theorem isoLeaf26_69_ok : tree7 strictRay26 (1 : ℤ) ![40, 16, 0, 0] ![48, 32, 16, 16] isoLeaf26_69 := by
  change leaf7 strictRay26 (1 : ℤ) ![40, 16, 0, 0] ![48, 32, 16, 16] (some (3 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def isoSub26_32_2 : GridTree := .split 0 40 isoLeaf26_70 isoLeaf26_69
theorem isoSub26_32_2_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 0, 0] ![48, 32, 16, 16] isoSub26_32_2 := by
  change (![32, 16, 0, 0] : IV) (0 : I) ≤ 40 ∧ 40 ≤ (![48, 32, 16, 16] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 16, 0, 0] (Function.update ![48, 32, 16, 16] (0 : I) 40) isoLeaf26_70 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 16, 0, 0] (0 : I) 40) ![48, 32, 16, 16] isoLeaf26_69
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 16, 16] : IV) (0 : I) 40 = ![40, 32, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_70_ok
  · have eq : Function.update (![32, 16, 0, 0] : IV) (0 : I) 40 = ![40, 16, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_69_ok

def isoLeaf26_68 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_68_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 0, 16] ![40, 24, 8, 32] isoLeaf26_68 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 16, 0, 16] ![40, 24, 8, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_67 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_67_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 8, 16] ![40, 24, 16, 24] isoLeaf26_67 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 16, 8, 16] ![40, 24, 16, 24] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_66 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_66_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 8, 24] ![36, 24, 16, 32] isoLeaf26_66 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 16, 8, 24] ![36, 24, 16, 32] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_65 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_65_ok : tree7 strictRay26 (1 : ℤ) ![36, 16, 8, 24] ![40, 24, 16, 32] isoLeaf26_65 := by
  change leaf7 strictRay26 (1 : ℤ) ![36, 16, 8, 24] ![40, 24, 16, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_32_7 : GridTree := .split 0 36 isoLeaf26_66 isoLeaf26_65
theorem isoSub26_32_7_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 8, 24] ![40, 24, 16, 32] isoSub26_32_7 := by
  change (![32, 16, 8, 24] : IV) (0 : I) ≤ 36 ∧ 36 ≤ (![40, 24, 16, 32] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 16, 8, 24] (Function.update ![40, 24, 16, 32] (0 : I) 36) isoLeaf26_66 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 16, 8, 24] (0 : I) 36) ![40, 24, 16, 32] isoLeaf26_65
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 24, 16, 32] : IV) (0 : I) 36 = ![36, 24, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_66_ok
  · have eq : Function.update (![32, 16, 8, 24] : IV) (0 : I) 36 = ![36, 16, 8, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_65_ok

def isoSub26_32_8 : GridTree := .split 3 24 isoLeaf26_67 isoSub26_32_7
theorem isoSub26_32_8_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 8, 16] ![40, 24, 16, 32] isoSub26_32_8 := by
  change (![32, 16, 8, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![40, 24, 16, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 16, 8, 16] (Function.update ![40, 24, 16, 32] (3 : I) 24) isoLeaf26_67 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 16, 8, 16] (3 : I) 24) ![40, 24, 16, 32] isoSub26_32_7
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 24, 16, 32] : IV) (3 : I) 24 = ![40, 24, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_67_ok
  · have eq : Function.update (![32, 16, 8, 16] : IV) (3 : I) 24 = ![32, 16, 8, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_32_7_ok

def isoSub26_32_9 : GridTree := .split 2 8 isoLeaf26_68 isoSub26_32_8
theorem isoSub26_32_9_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 0, 16] ![40, 24, 16, 32] isoSub26_32_9 := by
  change (![32, 16, 0, 16] : IV) (2 : I) ≤ 8 ∧ 8 ≤ (![40, 24, 16, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 16, 0, 16] (Function.update ![40, 24, 16, 32] (2 : I) 8) isoLeaf26_68 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 16, 0, 16] (2 : I) 8) ![40, 24, 16, 32] isoSub26_32_8
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 24, 16, 32] : IV) (2 : I) 8 = ![40, 24, 8, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_68_ok
  · have eq : Function.update (![32, 16, 0, 16] : IV) (2 : I) 8 = ![32, 16, 8, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_32_8_ok

def isoLeaf26_64 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_64_ok : tree7 strictRay26 (1 : ℤ) ![32, 24, 0, 16] ![40, 32, 8, 24] isoLeaf26_64 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 24, 0, 16] ![40, 32, 8, 24] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_63 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_63_ok : tree7 strictRay26 (1 : ℤ) ![32, 24, 0, 24] ![36, 32, 8, 32] isoLeaf26_63 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 24, 0, 24] ![36, 32, 8, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_62 : GridTree := .leaf (some (3 : M)) ![1, 1, 0, 1, 1, 1]
theorem isoLeaf26_62_ok : tree7 strictRay26 (1 : ℤ) ![36, 24, 0, 24] ![40, 32, 8, 32] isoLeaf26_62 := by
  change leaf7 strictRay26 (1 : ℤ) ![36, 24, 0, 24] ![40, 32, 8, 32] (some (3 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def isoSub26_32_13 : GridTree := .split 0 36 isoLeaf26_63 isoLeaf26_62
theorem isoSub26_32_13_ok : tree7 strictRay26 (1 : ℤ) ![32, 24, 0, 24] ![40, 32, 8, 32] isoSub26_32_13 := by
  change (![32, 24, 0, 24] : IV) (0 : I) ≤ 36 ∧ 36 ≤ (![40, 32, 8, 32] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 24, 0, 24] (Function.update ![40, 32, 8, 32] (0 : I) 36) isoLeaf26_63 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 24, 0, 24] (0 : I) 36) ![40, 32, 8, 32] isoLeaf26_62
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 32, 8, 32] : IV) (0 : I) 36 = ![36, 32, 8, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_63_ok
  · have eq : Function.update (![32, 24, 0, 24] : IV) (0 : I) 36 = ![36, 24, 0, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_62_ok

def isoSub26_32_14 : GridTree := .split 3 24 isoLeaf26_64 isoSub26_32_13
theorem isoSub26_32_14_ok : tree7 strictRay26 (1 : ℤ) ![32, 24, 0, 16] ![40, 32, 8, 32] isoSub26_32_14 := by
  change (![32, 24, 0, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![40, 32, 8, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 24, 0, 16] (Function.update ![40, 32, 8, 32] (3 : I) 24) isoLeaf26_64 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 24, 0, 16] (3 : I) 24) ![40, 32, 8, 32] isoSub26_32_13
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 32, 8, 32] : IV) (3 : I) 24 = ![40, 32, 8, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_64_ok
  · have eq : Function.update (![32, 24, 0, 16] : IV) (3 : I) 24 = ![32, 24, 0, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_32_13_ok

def isoLeaf26_61 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_61_ok : tree7 strictRay26 (1 : ℤ) ![32, 24, 8, 16] ![36, 32, 16, 24] isoLeaf26_61 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 24, 8, 16] ![36, 32, 16, 24] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_60 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_60_ok : tree7 strictRay26 (1 : ℤ) ![36, 24, 8, 16] ![40, 32, 16, 24] isoLeaf26_60 := by
  change leaf7 strictRay26 (1 : ℤ) ![36, 24, 8, 16] ![40, 32, 16, 24] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_32_17 : GridTree := .split 0 36 isoLeaf26_61 isoLeaf26_60
theorem isoSub26_32_17_ok : tree7 strictRay26 (1 : ℤ) ![32, 24, 8, 16] ![40, 32, 16, 24] isoSub26_32_17 := by
  change (![32, 24, 8, 16] : IV) (0 : I) ≤ 36 ∧ 36 ≤ (![40, 32, 16, 24] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 24, 8, 16] (Function.update ![40, 32, 16, 24] (0 : I) 36) isoLeaf26_61 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 24, 8, 16] (0 : I) 36) ![40, 32, 16, 24] isoLeaf26_60
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 32, 16, 24] : IV) (0 : I) 36 = ![36, 32, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_61_ok
  · have eq : Function.update (![32, 24, 8, 16] : IV) (0 : I) 36 = ![36, 24, 8, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_60_ok

def isoLeaf26_59 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_59_ok : tree7 strictRay26 (1 : ℤ) ![32, 24, 8, 24] ![40, 32, 16, 32] isoLeaf26_59 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 24, 8, 24] ![40, 32, 16, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_32_19 : GridTree := .split 3 24 isoSub26_32_17 isoLeaf26_59
theorem isoSub26_32_19_ok : tree7 strictRay26 (1 : ℤ) ![32, 24, 8, 16] ![40, 32, 16, 32] isoSub26_32_19 := by
  change (![32, 24, 8, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![40, 32, 16, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 24, 8, 16] (Function.update ![40, 32, 16, 32] (3 : I) 24) isoSub26_32_17 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 24, 8, 16] (3 : I) 24) ![40, 32, 16, 32] isoLeaf26_59
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 32, 16, 32] : IV) (3 : I) 24 = ![40, 32, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_32_17_ok
  · have eq : Function.update (![32, 24, 8, 16] : IV) (3 : I) 24 = ![32, 24, 8, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_59_ok

def isoSub26_32_20 : GridTree := .split 2 8 isoSub26_32_14 isoSub26_32_19
theorem isoSub26_32_20_ok : tree7 strictRay26 (1 : ℤ) ![32, 24, 0, 16] ![40, 32, 16, 32] isoSub26_32_20 := by
  change (![32, 24, 0, 16] : IV) (2 : I) ≤ 8 ∧ 8 ≤ (![40, 32, 16, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 24, 0, 16] (Function.update ![40, 32, 16, 32] (2 : I) 8) isoSub26_32_14 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 24, 0, 16] (2 : I) 8) ![40, 32, 16, 32] isoSub26_32_19
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 32, 16, 32] : IV) (2 : I) 8 = ![40, 32, 8, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_32_14_ok
  · have eq : Function.update (![32, 24, 0, 16] : IV) (2 : I) 8 = ![32, 24, 8, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_32_19_ok

def isoSub26_32_21 : GridTree := .split 1 24 isoSub26_32_9 isoSub26_32_20
theorem isoSub26_32_21_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 0, 16] ![40, 32, 16, 32] isoSub26_32_21 := by
  change (![32, 16, 0, 16] : IV) (1 : I) ≤ 24 ∧ 24 ≤ (![40, 32, 16, 32] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 16, 0, 16] (Function.update ![40, 32, 16, 32] (1 : I) 24) isoSub26_32_9 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 16, 0, 16] (1 : I) 24) ![40, 32, 16, 32] isoSub26_32_20
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 32, 16, 32] : IV) (1 : I) 24 = ![40, 24, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_32_9_ok
  · have eq : Function.update (![32, 16, 0, 16] : IV) (1 : I) 24 = ![32, 24, 0, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_32_20_ok

def isoLeaf26_58 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_58_ok : tree7 strictRay26 (1 : ℤ) ![40, 16, 0, 16] ![48, 32, 16, 32] isoLeaf26_58 := by
  change leaf7 strictRay26 (1 : ℤ) ![40, 16, 0, 16] ![48, 32, 16, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_32_23 : GridTree := .split 0 40 isoSub26_32_21 isoLeaf26_58
theorem isoSub26_32_23_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 0, 16] ![48, 32, 16, 32] isoSub26_32_23 := by
  change (![32, 16, 0, 16] : IV) (0 : I) ≤ 40 ∧ 40 ≤ (![48, 32, 16, 32] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 16, 0, 16] (Function.update ![48, 32, 16, 32] (0 : I) 40) isoSub26_32_21 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 16, 0, 16] (0 : I) 40) ![48, 32, 16, 32] isoLeaf26_58
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 16, 32] : IV) (0 : I) 40 = ![40, 32, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_32_21_ok
  · have eq : Function.update (![32, 16, 0, 16] : IV) (0 : I) 40 = ![40, 16, 0, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_58_ok

def isoSub26_32_24 : GridTree := .split 3 16 isoSub26_32_2 isoSub26_32_23
theorem isoSub26_32_24_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 0, 0] ![48, 32, 16, 32] isoSub26_32_24 := by
  change (![32, 16, 0, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![48, 32, 16, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 16, 0, 0] (Function.update ![48, 32, 16, 32] (3 : I) 16) isoSub26_32_2 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 16, 0, 0] (3 : I) 16) ![48, 32, 16, 32] isoSub26_32_23
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 16, 32] : IV) (3 : I) 16 = ![48, 32, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_32_2_ok
  · have eq : Function.update (![32, 16, 0, 0] : IV) (3 : I) 16 = ![32, 16, 0, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_32_23_ok

end MathProofs.ConcaveCoverage.Box
