import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_57 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_57_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 16, 0] ![40, 24, 24, 16] isoLeaf26_57 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 16, 16, 0] ![40, 24, 24, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_56 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_56_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 24, 0] ![40, 24, 32, 8] isoLeaf26_56 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 16, 24, 0] ![40, 24, 32, 8] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_55 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_55_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 24, 8] ![36, 24, 32, 16] isoLeaf26_55 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 16, 24, 8] ![36, 24, 32, 16] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_54 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_54_ok : tree7 strictRay26 (1 : ℤ) ![36, 16, 24, 8] ![40, 24, 32, 16] isoLeaf26_54 := by
  change leaf7 strictRay26 (1 : ℤ) ![36, 16, 24, 8] ![40, 24, 32, 16] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_33_4 : GridTree := .split 0 36 isoLeaf26_55 isoLeaf26_54
theorem isoSub26_33_4_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 24, 8] ![40, 24, 32, 16] isoSub26_33_4 := by
  change (![32, 16, 24, 8] : IV) (0 : I) ≤ 36 ∧ 36 ≤ (![40, 24, 32, 16] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 16, 24, 8] (Function.update ![40, 24, 32, 16] (0 : I) 36) isoLeaf26_55 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 16, 24, 8] (0 : I) 36) ![40, 24, 32, 16] isoLeaf26_54
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 24, 32, 16] : IV) (0 : I) 36 = ![36, 24, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_55_ok
  · have eq : Function.update (![32, 16, 24, 8] : IV) (0 : I) 36 = ![36, 16, 24, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_54_ok

def isoSub26_33_5 : GridTree := .split 3 8 isoLeaf26_56 isoSub26_33_4
theorem isoSub26_33_5_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 24, 0] ![40, 24, 32, 16] isoSub26_33_5 := by
  change (![32, 16, 24, 0] : IV) (3 : I) ≤ 8 ∧ 8 ≤ (![40, 24, 32, 16] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 16, 24, 0] (Function.update ![40, 24, 32, 16] (3 : I) 8) isoLeaf26_56 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 16, 24, 0] (3 : I) 8) ![40, 24, 32, 16] isoSub26_33_4
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 24, 32, 16] : IV) (3 : I) 8 = ![40, 24, 32, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_56_ok
  · have eq : Function.update (![32, 16, 24, 0] : IV) (3 : I) 8 = ![32, 16, 24, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_33_4_ok

def isoSub26_33_6 : GridTree := .split 2 24 isoLeaf26_57 isoSub26_33_5
theorem isoSub26_33_6_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 16, 0] ![40, 24, 32, 16] isoSub26_33_6 := by
  change (![32, 16, 16, 0] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![40, 24, 32, 16] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 16, 16, 0] (Function.update ![40, 24, 32, 16] (2 : I) 24) isoLeaf26_57 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 16, 16, 0] (2 : I) 24) ![40, 24, 32, 16] isoSub26_33_5
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 24, 32, 16] : IV) (2 : I) 24 = ![40, 24, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_57_ok
  · have eq : Function.update (![32, 16, 16, 0] : IV) (2 : I) 24 = ![32, 16, 24, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_33_5_ok

def isoLeaf26_53 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_53_ok : tree7 strictRay26 (1 : ℤ) ![32, 24, 16, 0] ![40, 32, 24, 8] isoLeaf26_53 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 24, 16, 0] ![40, 32, 24, 8] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_52 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_52_ok : tree7 strictRay26 (1 : ℤ) ![32, 24, 16, 8] ![36, 32, 24, 16] isoLeaf26_52 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 24, 16, 8] ![36, 32, 24, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_51 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_51_ok : tree7 strictRay26 (1 : ℤ) ![36, 24, 16, 8] ![40, 32, 24, 16] isoLeaf26_51 := by
  change leaf7 strictRay26 (1 : ℤ) ![36, 24, 16, 8] ![40, 32, 24, 16] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_33_10 : GridTree := .split 0 36 isoLeaf26_52 isoLeaf26_51
theorem isoSub26_33_10_ok : tree7 strictRay26 (1 : ℤ) ![32, 24, 16, 8] ![40, 32, 24, 16] isoSub26_33_10 := by
  change (![32, 24, 16, 8] : IV) (0 : I) ≤ 36 ∧ 36 ≤ (![40, 32, 24, 16] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 24, 16, 8] (Function.update ![40, 32, 24, 16] (0 : I) 36) isoLeaf26_52 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 24, 16, 8] (0 : I) 36) ![40, 32, 24, 16] isoLeaf26_51
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 32, 24, 16] : IV) (0 : I) 36 = ![36, 32, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_52_ok
  · have eq : Function.update (![32, 24, 16, 8] : IV) (0 : I) 36 = ![36, 24, 16, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_51_ok

def isoSub26_33_11 : GridTree := .split 3 8 isoLeaf26_53 isoSub26_33_10
theorem isoSub26_33_11_ok : tree7 strictRay26 (1 : ℤ) ![32, 24, 16, 0] ![40, 32, 24, 16] isoSub26_33_11 := by
  change (![32, 24, 16, 0] : IV) (3 : I) ≤ 8 ∧ 8 ≤ (![40, 32, 24, 16] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 24, 16, 0] (Function.update ![40, 32, 24, 16] (3 : I) 8) isoLeaf26_53 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 24, 16, 0] (3 : I) 8) ![40, 32, 24, 16] isoSub26_33_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 32, 24, 16] : IV) (3 : I) 8 = ![40, 32, 24, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_53_ok
  · have eq : Function.update (![32, 24, 16, 0] : IV) (3 : I) 8 = ![32, 24, 16, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_33_10_ok

def isoLeaf26_50 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_50_ok : tree7 strictRay26 (1 : ℤ) ![32, 24, 24, 0] ![36, 32, 32, 8] isoLeaf26_50 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 24, 24, 0] ![36, 32, 32, 8] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_49 : GridTree := .leaf (some (3 : M)) ![1, 1, 0, 1, 1, 1]
theorem isoLeaf26_49_ok : tree7 strictRay26 (1 : ℤ) ![36, 24, 24, 0] ![40, 32, 32, 8] isoLeaf26_49 := by
  change leaf7 strictRay26 (1 : ℤ) ![36, 24, 24, 0] ![40, 32, 32, 8] (some (3 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def isoSub26_33_14 : GridTree := .split 0 36 isoLeaf26_50 isoLeaf26_49
theorem isoSub26_33_14_ok : tree7 strictRay26 (1 : ℤ) ![32, 24, 24, 0] ![40, 32, 32, 8] isoSub26_33_14 := by
  change (![32, 24, 24, 0] : IV) (0 : I) ≤ 36 ∧ 36 ≤ (![40, 32, 32, 8] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 24, 24, 0] (Function.update ![40, 32, 32, 8] (0 : I) 36) isoLeaf26_50 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 24, 24, 0] (0 : I) 36) ![40, 32, 32, 8] isoLeaf26_49
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 32, 32, 8] : IV) (0 : I) 36 = ![36, 32, 32, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_50_ok
  · have eq : Function.update (![32, 24, 24, 0] : IV) (0 : I) 36 = ![36, 24, 24, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_49_ok

def isoLeaf26_48 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_48_ok : tree7 strictRay26 (1 : ℤ) ![32, 24, 24, 8] ![40, 32, 32, 16] isoLeaf26_48 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 24, 24, 8] ![40, 32, 32, 16] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_33_16 : GridTree := .split 3 8 isoSub26_33_14 isoLeaf26_48
theorem isoSub26_33_16_ok : tree7 strictRay26 (1 : ℤ) ![32, 24, 24, 0] ![40, 32, 32, 16] isoSub26_33_16 := by
  change (![32, 24, 24, 0] : IV) (3 : I) ≤ 8 ∧ 8 ≤ (![40, 32, 32, 16] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 24, 24, 0] (Function.update ![40, 32, 32, 16] (3 : I) 8) isoSub26_33_14 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 24, 24, 0] (3 : I) 8) ![40, 32, 32, 16] isoLeaf26_48
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 32, 32, 16] : IV) (3 : I) 8 = ![40, 32, 32, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_33_14_ok
  · have eq : Function.update (![32, 24, 24, 0] : IV) (3 : I) 8 = ![32, 24, 24, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_48_ok

def isoSub26_33_17 : GridTree := .split 2 24 isoSub26_33_11 isoSub26_33_16
theorem isoSub26_33_17_ok : tree7 strictRay26 (1 : ℤ) ![32, 24, 16, 0] ![40, 32, 32, 16] isoSub26_33_17 := by
  change (![32, 24, 16, 0] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![40, 32, 32, 16] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 24, 16, 0] (Function.update ![40, 32, 32, 16] (2 : I) 24) isoSub26_33_11 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 24, 16, 0] (2 : I) 24) ![40, 32, 32, 16] isoSub26_33_16
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 32, 32, 16] : IV) (2 : I) 24 = ![40, 32, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_33_11_ok
  · have eq : Function.update (![32, 24, 16, 0] : IV) (2 : I) 24 = ![32, 24, 24, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_33_16_ok

def isoSub26_33_18 : GridTree := .split 1 24 isoSub26_33_6 isoSub26_33_17
theorem isoSub26_33_18_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 16, 0] ![40, 32, 32, 16] isoSub26_33_18 := by
  change (![32, 16, 16, 0] : IV) (1 : I) ≤ 24 ∧ 24 ≤ (![40, 32, 32, 16] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 16, 16, 0] (Function.update ![40, 32, 32, 16] (1 : I) 24) isoSub26_33_6 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 16, 16, 0] (1 : I) 24) ![40, 32, 32, 16] isoSub26_33_17
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 32, 32, 16] : IV) (1 : I) 24 = ![40, 24, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_33_6_ok
  · have eq : Function.update (![32, 16, 16, 0] : IV) (1 : I) 24 = ![32, 24, 16, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_33_17_ok

def isoLeaf26_47 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_47_ok : tree7 strictRay26 (1 : ℤ) ![40, 16, 16, 0] ![48, 32, 32, 16] isoLeaf26_47 := by
  change leaf7 strictRay26 (1 : ℤ) ![40, 16, 16, 0] ![48, 32, 32, 16] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_33_20 : GridTree := .split 0 40 isoSub26_33_18 isoLeaf26_47
theorem isoSub26_33_20_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 16, 0] ![48, 32, 32, 16] isoSub26_33_20 := by
  change (![32, 16, 16, 0] : IV) (0 : I) ≤ 40 ∧ 40 ≤ (![48, 32, 32, 16] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 16, 16, 0] (Function.update ![48, 32, 32, 16] (0 : I) 40) isoSub26_33_18 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 16, 16, 0] (0 : I) 40) ![48, 32, 32, 16] isoLeaf26_47
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 32, 16] : IV) (0 : I) 40 = ![40, 32, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_33_18_ok
  · have eq : Function.update (![32, 16, 16, 0] : IV) (0 : I) 40 = ![40, 16, 16, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_47_ok

end MathProofs.ConcaveCoverage.Box
