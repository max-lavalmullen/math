import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_83 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_83_ok : tree7 strictRay26 (1 : ℤ) ![32, 0, 16, 0] ![40, 16, 32, 16] isoLeaf26_83 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 0, 16, 0] ![40, 16, 32, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_82 : GridTree := .leaf (some (3 : M)) ![1, 1, 1, 0, 1, 1]
theorem isoLeaf26_82_ok : tree7 strictRay26 (1 : ℤ) ![40, 0, 16, 0] ![48, 16, 32, 16] isoLeaf26_82 := by
  change leaf7 strictRay26 (1 : ℤ) ![40, 0, 16, 0] ![48, 16, 32, 16] (some (3 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def isoSub26_31_2 : GridTree := .split 0 40 isoLeaf26_83 isoLeaf26_82
theorem isoSub26_31_2_ok : tree7 strictRay26 (1 : ℤ) ![32, 0, 16, 0] ![48, 16, 32, 16] isoSub26_31_2 := by
  change (![32, 0, 16, 0] : IV) (0 : I) ≤ 40 ∧ 40 ≤ (![48, 16, 32, 16] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 0, 16, 0] (Function.update ![48, 16, 32, 16] (0 : I) 40) isoLeaf26_83 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 0, 16, 0] (0 : I) 40) ![48, 16, 32, 16] isoLeaf26_82
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 16, 32, 16] : IV) (0 : I) 40 = ![40, 16, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_83_ok
  · have eq : Function.update (![32, 0, 16, 0] : IV) (0 : I) 40 = ![40, 0, 16, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_82_ok

def isoLeaf26_81 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_81_ok : tree7 strictRay26 (1 : ℤ) ![32, 0, 16, 16] ![40, 8, 24, 32] isoLeaf26_81 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 0, 16, 16] ![40, 8, 24, 32] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_80 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_80_ok : tree7 strictRay26 (1 : ℤ) ![32, 0, 24, 16] ![40, 8, 32, 24] isoLeaf26_80 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 0, 24, 16] ![40, 8, 32, 24] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_79 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_79_ok : tree7 strictRay26 (1 : ℤ) ![32, 0, 24, 24] ![36, 8, 32, 32] isoLeaf26_79 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 0, 24, 24] ![36, 8, 32, 32] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_78 : GridTree := .leaf (some (5 : M)) ![1, 1, 1, 0, 1, 1]
theorem isoLeaf26_78_ok : tree7 strictRay26 (1 : ℤ) ![36, 0, 24, 24] ![40, 8, 32, 32] isoLeaf26_78 := by
  change leaf7 strictRay26 (1 : ℤ) ![36, 0, 24, 24] ![40, 8, 32, 32] (some (5 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def isoSub26_31_7 : GridTree := .split 0 36 isoLeaf26_79 isoLeaf26_78
theorem isoSub26_31_7_ok : tree7 strictRay26 (1 : ℤ) ![32, 0, 24, 24] ![40, 8, 32, 32] isoSub26_31_7 := by
  change (![32, 0, 24, 24] : IV) (0 : I) ≤ 36 ∧ 36 ≤ (![40, 8, 32, 32] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 0, 24, 24] (Function.update ![40, 8, 32, 32] (0 : I) 36) isoLeaf26_79 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 0, 24, 24] (0 : I) 36) ![40, 8, 32, 32] isoLeaf26_78
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 8, 32, 32] : IV) (0 : I) 36 = ![36, 8, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_79_ok
  · have eq : Function.update (![32, 0, 24, 24] : IV) (0 : I) 36 = ![36, 0, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_78_ok

def isoSub26_31_8 : GridTree := .split 3 24 isoLeaf26_80 isoSub26_31_7
theorem isoSub26_31_8_ok : tree7 strictRay26 (1 : ℤ) ![32, 0, 24, 16] ![40, 8, 32, 32] isoSub26_31_8 := by
  change (![32, 0, 24, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![40, 8, 32, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 0, 24, 16] (Function.update ![40, 8, 32, 32] (3 : I) 24) isoLeaf26_80 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 0, 24, 16] (3 : I) 24) ![40, 8, 32, 32] isoSub26_31_7
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 8, 32, 32] : IV) (3 : I) 24 = ![40, 8, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_80_ok
  · have eq : Function.update (![32, 0, 24, 16] : IV) (3 : I) 24 = ![32, 0, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_31_7_ok

def isoSub26_31_9 : GridTree := .split 2 24 isoLeaf26_81 isoSub26_31_8
theorem isoSub26_31_9_ok : tree7 strictRay26 (1 : ℤ) ![32, 0, 16, 16] ![40, 8, 32, 32] isoSub26_31_9 := by
  change (![32, 0, 16, 16] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![40, 8, 32, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 0, 16, 16] (Function.update ![40, 8, 32, 32] (2 : I) 24) isoLeaf26_81 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 0, 16, 16] (2 : I) 24) ![40, 8, 32, 32] isoSub26_31_8
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 8, 32, 32] : IV) (2 : I) 24 = ![40, 8, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_81_ok
  · have eq : Function.update (![32, 0, 16, 16] : IV) (2 : I) 24 = ![32, 0, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_31_8_ok

def isoLeaf26_77 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_77_ok : tree7 strictRay26 (1 : ℤ) ![32, 8, 16, 16] ![40, 16, 24, 24] isoLeaf26_77 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 8, 16, 16] ![40, 16, 24, 24] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_76 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_76_ok : tree7 strictRay26 (1 : ℤ) ![32, 8, 16, 24] ![36, 16, 24, 32] isoLeaf26_76 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 8, 16, 24] ![36, 16, 24, 32] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_75 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_75_ok : tree7 strictRay26 (1 : ℤ) ![36, 8, 16, 24] ![40, 16, 24, 32] isoLeaf26_75 := by
  change leaf7 strictRay26 (1 : ℤ) ![36, 8, 16, 24] ![40, 16, 24, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_31_13 : GridTree := .split 0 36 isoLeaf26_76 isoLeaf26_75
theorem isoSub26_31_13_ok : tree7 strictRay26 (1 : ℤ) ![32, 8, 16, 24] ![40, 16, 24, 32] isoSub26_31_13 := by
  change (![32, 8, 16, 24] : IV) (0 : I) ≤ 36 ∧ 36 ≤ (![40, 16, 24, 32] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 8, 16, 24] (Function.update ![40, 16, 24, 32] (0 : I) 36) isoLeaf26_76 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 8, 16, 24] (0 : I) 36) ![40, 16, 24, 32] isoLeaf26_75
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 16, 24, 32] : IV) (0 : I) 36 = ![36, 16, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_76_ok
  · have eq : Function.update (![32, 8, 16, 24] : IV) (0 : I) 36 = ![36, 8, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_75_ok

def isoSub26_31_14 : GridTree := .split 3 24 isoLeaf26_77 isoSub26_31_13
theorem isoSub26_31_14_ok : tree7 strictRay26 (1 : ℤ) ![32, 8, 16, 16] ![40, 16, 24, 32] isoSub26_31_14 := by
  change (![32, 8, 16, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![40, 16, 24, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 8, 16, 16] (Function.update ![40, 16, 24, 32] (3 : I) 24) isoLeaf26_77 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 8, 16, 16] (3 : I) 24) ![40, 16, 24, 32] isoSub26_31_13
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 16, 24, 32] : IV) (3 : I) 24 = ![40, 16, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_77_ok
  · have eq : Function.update (![32, 8, 16, 16] : IV) (3 : I) 24 = ![32, 8, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_31_13_ok

def isoLeaf26_74 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_74_ok : tree7 strictRay26 (1 : ℤ) ![32, 8, 24, 16] ![36, 16, 32, 24] isoLeaf26_74 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 8, 24, 16] ![36, 16, 32, 24] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_73 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_73_ok : tree7 strictRay26 (1 : ℤ) ![36, 8, 24, 16] ![40, 16, 32, 24] isoLeaf26_73 := by
  change leaf7 strictRay26 (1 : ℤ) ![36, 8, 24, 16] ![40, 16, 32, 24] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_31_17 : GridTree := .split 0 36 isoLeaf26_74 isoLeaf26_73
theorem isoSub26_31_17_ok : tree7 strictRay26 (1 : ℤ) ![32, 8, 24, 16] ![40, 16, 32, 24] isoSub26_31_17 := by
  change (![32, 8, 24, 16] : IV) (0 : I) ≤ 36 ∧ 36 ≤ (![40, 16, 32, 24] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 8, 24, 16] (Function.update ![40, 16, 32, 24] (0 : I) 36) isoLeaf26_74 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 8, 24, 16] (0 : I) 36) ![40, 16, 32, 24] isoLeaf26_73
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 16, 32, 24] : IV) (0 : I) 36 = ![36, 16, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_74_ok
  · have eq : Function.update (![32, 8, 24, 16] : IV) (0 : I) 36 = ![36, 8, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_73_ok

def isoLeaf26_72 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_72_ok : tree7 strictRay26 (1 : ℤ) ![32, 8, 24, 24] ![40, 16, 32, 32] isoLeaf26_72 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 8, 24, 24] ![40, 16, 32, 32] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_31_19 : GridTree := .split 3 24 isoSub26_31_17 isoLeaf26_72
theorem isoSub26_31_19_ok : tree7 strictRay26 (1 : ℤ) ![32, 8, 24, 16] ![40, 16, 32, 32] isoSub26_31_19 := by
  change (![32, 8, 24, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![40, 16, 32, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 8, 24, 16] (Function.update ![40, 16, 32, 32] (3 : I) 24) isoSub26_31_17 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 8, 24, 16] (3 : I) 24) ![40, 16, 32, 32] isoLeaf26_72
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 16, 32, 32] : IV) (3 : I) 24 = ![40, 16, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_31_17_ok
  · have eq : Function.update (![32, 8, 24, 16] : IV) (3 : I) 24 = ![32, 8, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_72_ok

def isoSub26_31_20 : GridTree := .split 2 24 isoSub26_31_14 isoSub26_31_19
theorem isoSub26_31_20_ok : tree7 strictRay26 (1 : ℤ) ![32, 8, 16, 16] ![40, 16, 32, 32] isoSub26_31_20 := by
  change (![32, 8, 16, 16] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![40, 16, 32, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 8, 16, 16] (Function.update ![40, 16, 32, 32] (2 : I) 24) isoSub26_31_14 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 8, 16, 16] (2 : I) 24) ![40, 16, 32, 32] isoSub26_31_19
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 16, 32, 32] : IV) (2 : I) 24 = ![40, 16, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_31_14_ok
  · have eq : Function.update (![32, 8, 16, 16] : IV) (2 : I) 24 = ![32, 8, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_31_19_ok

def isoSub26_31_21 : GridTree := .split 1 8 isoSub26_31_9 isoSub26_31_20
theorem isoSub26_31_21_ok : tree7 strictRay26 (1 : ℤ) ![32, 0, 16, 16] ![40, 16, 32, 32] isoSub26_31_21 := by
  change (![32, 0, 16, 16] : IV) (1 : I) ≤ 8 ∧ 8 ≤ (![40, 16, 32, 32] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 0, 16, 16] (Function.update ![40, 16, 32, 32] (1 : I) 8) isoSub26_31_9 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 0, 16, 16] (1 : I) 8) ![40, 16, 32, 32] isoSub26_31_20
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 16, 32, 32] : IV) (1 : I) 8 = ![40, 8, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_31_9_ok
  · have eq : Function.update (![32, 0, 16, 16] : IV) (1 : I) 8 = ![32, 8, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_31_20_ok

def isoLeaf26_71 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_71_ok : tree7 strictRay26 (1 : ℤ) ![40, 0, 16, 16] ![48, 16, 32, 32] isoLeaf26_71 := by
  change leaf7 strictRay26 (1 : ℤ) ![40, 0, 16, 16] ![48, 16, 32, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_31_23 : GridTree := .split 0 40 isoSub26_31_21 isoLeaf26_71
theorem isoSub26_31_23_ok : tree7 strictRay26 (1 : ℤ) ![32, 0, 16, 16] ![48, 16, 32, 32] isoSub26_31_23 := by
  change (![32, 0, 16, 16] : IV) (0 : I) ≤ 40 ∧ 40 ≤ (![48, 16, 32, 32] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 0, 16, 16] (Function.update ![48, 16, 32, 32] (0 : I) 40) isoSub26_31_21 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 0, 16, 16] (0 : I) 40) ![48, 16, 32, 32] isoLeaf26_71
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 16, 32, 32] : IV) (0 : I) 40 = ![40, 16, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_31_21_ok
  · have eq : Function.update (![32, 0, 16, 16] : IV) (0 : I) 40 = ![40, 0, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_71_ok

def isoSub26_31_24 : GridTree := .split 3 16 isoSub26_31_2 isoSub26_31_23
theorem isoSub26_31_24_ok : tree7 strictRay26 (1 : ℤ) ![32, 0, 16, 0] ![48, 16, 32, 32] isoSub26_31_24 := by
  change (![32, 0, 16, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![48, 16, 32, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 0, 16, 0] (Function.update ![48, 16, 32, 32] (3 : I) 16) isoSub26_31_2 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 0, 16, 0] (3 : I) 16) ![48, 16, 32, 32] isoSub26_31_23
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 16, 32, 32] : IV) (3 : I) 16 = ![48, 16, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_31_2_ok
  · have eq : Function.update (![32, 0, 16, 0] : IV) (3 : I) 16 = ![32, 0, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_31_23_ok

end MathProofs.ConcaveCoverage.Box
