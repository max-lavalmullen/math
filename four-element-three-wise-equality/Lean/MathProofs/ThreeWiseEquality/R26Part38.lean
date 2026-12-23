import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_14 : GridTree := .leaf (some (3 : M)) ![1, 1, 0, 1, 1, 1]
theorem isoLeaf26_14_ok : tree7 strictRay26 (1 : ℤ) ![32, 32, 0, 0] ![48, 48, 16, 16] isoLeaf26_14 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 32, 0, 0] ![48, 48, 16, 16] (some (3 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def isoLeaf26_13 : GridTree := .leaf (some (3 : M)) ![1, 1, 0, 1, 1, 1]
theorem isoLeaf26_13_ok : tree7 strictRay26 (1 : ℤ) ![32, 32, 0, 16] ![40, 40, 8, 32] isoLeaf26_13 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 32, 0, 16] ![40, 40, 8, 32] (some (3 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def isoLeaf26_12 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_12_ok : tree7 strictRay26 (1 : ℤ) ![32, 32, 8, 16] ![40, 40, 16, 32] isoLeaf26_12 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 32, 8, 16] ![40, 40, 16, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_38_3 : GridTree := .split 2 8 isoLeaf26_13 isoLeaf26_12
theorem isoSub26_38_3_ok : tree7 strictRay26 (1 : ℤ) ![32, 32, 0, 16] ![40, 40, 16, 32] isoSub26_38_3 := by
  change (![32, 32, 0, 16] : IV) (2 : I) ≤ 8 ∧ 8 ≤ (![40, 40, 16, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 32, 0, 16] (Function.update ![40, 40, 16, 32] (2 : I) 8) isoLeaf26_13 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 32, 0, 16] (2 : I) 8) ![40, 40, 16, 32] isoLeaf26_12
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 40, 16, 32] : IV) (2 : I) 8 = ![40, 40, 8, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_13_ok
  · have eq : Function.update (![32, 32, 0, 16] : IV) (2 : I) 8 = ![32, 32, 8, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_12_ok

def isoLeaf26_11 : GridTree := .leaf (some (0 : M)) ![1, 1, 0, 1, 1, 1]
theorem isoLeaf26_11_ok : tree7 strictRay26 (1 : ℤ) ![32, 40, 0, 16] ![40, 48, 16, 32] isoLeaf26_11 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 40, 0, 16] ![40, 48, 16, 32] (some (0 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def isoSub26_38_5 : GridTree := .split 1 40 isoSub26_38_3 isoLeaf26_11
theorem isoSub26_38_5_ok : tree7 strictRay26 (1 : ℤ) ![32, 32, 0, 16] ![40, 48, 16, 32] isoSub26_38_5 := by
  change (![32, 32, 0, 16] : IV) (1 : I) ≤ 40 ∧ 40 ≤ (![40, 48, 16, 32] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 32, 0, 16] (Function.update ![40, 48, 16, 32] (1 : I) 40) isoSub26_38_3 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 32, 0, 16] (1 : I) 40) ![40, 48, 16, 32] isoLeaf26_11
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 48, 16, 32] : IV) (1 : I) 40 = ![40, 40, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_38_3_ok
  · have eq : Function.update (![32, 32, 0, 16] : IV) (1 : I) 40 = ![32, 40, 0, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_11_ok

def isoLeaf26_10 : GridTree := .leaf (some (3 : M)) ![1, 1, 0, 1, 1, 1]
theorem isoLeaf26_10_ok : tree7 strictRay26 (1 : ℤ) ![40, 32, 0, 16] ![48, 48, 16, 32] isoLeaf26_10 := by
  change leaf7 strictRay26 (1 : ℤ) ![40, 32, 0, 16] ![48, 48, 16, 32] (some (3 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def isoSub26_38_7 : GridTree := .split 0 40 isoSub26_38_5 isoLeaf26_10
theorem isoSub26_38_7_ok : tree7 strictRay26 (1 : ℤ) ![32, 32, 0, 16] ![48, 48, 16, 32] isoSub26_38_7 := by
  change (![32, 32, 0, 16] : IV) (0 : I) ≤ 40 ∧ 40 ≤ (![48, 48, 16, 32] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 32, 0, 16] (Function.update ![48, 48, 16, 32] (0 : I) 40) isoSub26_38_5 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 32, 0, 16] (0 : I) 40) ![48, 48, 16, 32] isoLeaf26_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 48, 16, 32] : IV) (0 : I) 40 = ![40, 48, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_38_5_ok
  · have eq : Function.update (![32, 32, 0, 16] : IV) (0 : I) 40 = ![40, 32, 0, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_10_ok

def isoSub26_38_8 : GridTree := .split 3 16 isoLeaf26_14 isoSub26_38_7
theorem isoSub26_38_8_ok : tree7 strictRay26 (1 : ℤ) ![32, 32, 0, 0] ![48, 48, 16, 32] isoSub26_38_8 := by
  change (![32, 32, 0, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![48, 48, 16, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 32, 0, 0] (Function.update ![48, 48, 16, 32] (3 : I) 16) isoLeaf26_14 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 32, 0, 0] (3 : I) 16) ![48, 48, 16, 32] isoSub26_38_7
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 48, 16, 32] : IV) (3 : I) 16 = ![48, 48, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_14_ok
  · have eq : Function.update (![32, 32, 0, 0] : IV) (3 : I) 16 = ![32, 32, 0, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_38_7_ok

def isoLeaf26_9 : GridTree := .leaf (some (3 : M)) ![1, 1, 0, 1, 1, 1]
theorem isoLeaf26_9_ok : tree7 strictRay26 (1 : ℤ) ![32, 32, 16, 0] ![40, 40, 24, 16] isoLeaf26_9 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 32, 16, 0] ![40, 40, 24, 16] (some (3 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def isoLeaf26_8 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_8_ok : tree7 strictRay26 (1 : ℤ) ![32, 32, 24, 0] ![40, 40, 32, 16] isoLeaf26_8 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 32, 24, 0] ![40, 40, 32, 16] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_38_11 : GridTree := .split 2 24 isoLeaf26_9 isoLeaf26_8
theorem isoSub26_38_11_ok : tree7 strictRay26 (1 : ℤ) ![32, 32, 16, 0] ![40, 40, 32, 16] isoSub26_38_11 := by
  change (![32, 32, 16, 0] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![40, 40, 32, 16] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 32, 16, 0] (Function.update ![40, 40, 32, 16] (2 : I) 24) isoLeaf26_9 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 32, 16, 0] (2 : I) 24) ![40, 40, 32, 16] isoLeaf26_8
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 40, 32, 16] : IV) (2 : I) 24 = ![40, 40, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_9_ok
  · have eq : Function.update (![32, 32, 16, 0] : IV) (2 : I) 24 = ![32, 32, 24, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_8_ok

def isoLeaf26_7 : GridTree := .leaf (some (0 : M)) ![1, 1, 0, 1, 1, 1]
theorem isoLeaf26_7_ok : tree7 strictRay26 (1 : ℤ) ![32, 40, 16, 0] ![40, 48, 32, 16] isoLeaf26_7 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 40, 16, 0] ![40, 48, 32, 16] (some (0 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def isoSub26_38_13 : GridTree := .split 1 40 isoSub26_38_11 isoLeaf26_7
theorem isoSub26_38_13_ok : tree7 strictRay26 (1 : ℤ) ![32, 32, 16, 0] ![40, 48, 32, 16] isoSub26_38_13 := by
  change (![32, 32, 16, 0] : IV) (1 : I) ≤ 40 ∧ 40 ≤ (![40, 48, 32, 16] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 32, 16, 0] (Function.update ![40, 48, 32, 16] (1 : I) 40) isoSub26_38_11 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 32, 16, 0] (1 : I) 40) ![40, 48, 32, 16] isoLeaf26_7
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 48, 32, 16] : IV) (1 : I) 40 = ![40, 40, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_38_11_ok
  · have eq : Function.update (![32, 32, 16, 0] : IV) (1 : I) 40 = ![32, 40, 16, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_7_ok

def isoLeaf26_6 : GridTree := .leaf (some (3 : M)) ![1, 1, 0, 1, 1, 1]
theorem isoLeaf26_6_ok : tree7 strictRay26 (1 : ℤ) ![40, 32, 16, 0] ![48, 48, 32, 16] isoLeaf26_6 := by
  change leaf7 strictRay26 (1 : ℤ) ![40, 32, 16, 0] ![48, 48, 32, 16] (some (3 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def isoSub26_38_15 : GridTree := .split 0 40 isoSub26_38_13 isoLeaf26_6
theorem isoSub26_38_15_ok : tree7 strictRay26 (1 : ℤ) ![32, 32, 16, 0] ![48, 48, 32, 16] isoSub26_38_15 := by
  change (![32, 32, 16, 0] : IV) (0 : I) ≤ 40 ∧ 40 ≤ (![48, 48, 32, 16] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 32, 16, 0] (Function.update ![48, 48, 32, 16] (0 : I) 40) isoSub26_38_13 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 32, 16, 0] (0 : I) 40) ![48, 48, 32, 16] isoLeaf26_6
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 48, 32, 16] : IV) (0 : I) 40 = ![40, 48, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_38_13_ok
  · have eq : Function.update (![32, 32, 16, 0] : IV) (0 : I) 40 = ![40, 32, 16, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_6_ok

def isoLeaf26_5 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_5_ok : tree7 strictRay26 (1 : ℤ) ![32, 32, 16, 16] ![48, 48, 32, 32] isoLeaf26_5 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 32, 16, 16] ![48, 48, 32, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_38_17 : GridTree := .split 3 16 isoSub26_38_15 isoLeaf26_5
theorem isoSub26_38_17_ok : tree7 strictRay26 (1 : ℤ) ![32, 32, 16, 0] ![48, 48, 32, 32] isoSub26_38_17 := by
  change (![32, 32, 16, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![48, 48, 32, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 32, 16, 0] (Function.update ![48, 48, 32, 32] (3 : I) 16) isoSub26_38_15 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 32, 16, 0] (3 : I) 16) ![48, 48, 32, 32] isoLeaf26_5
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 48, 32, 32] : IV) (3 : I) 16 = ![48, 48, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_38_15_ok
  · have eq : Function.update (![32, 32, 16, 0] : IV) (3 : I) 16 = ![32, 32, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_5_ok

def isoSub26_38_18 : GridTree := .split 2 16 isoSub26_38_8 isoSub26_38_17
theorem isoSub26_38_18_ok : tree7 strictRay26 (1 : ℤ) ![32, 32, 0, 0] ![48, 48, 32, 32] isoSub26_38_18 := by
  change (![32, 32, 0, 0] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![48, 48, 32, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 32, 0, 0] (Function.update ![48, 48, 32, 32] (2 : I) 16) isoSub26_38_8 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 32, 0, 0] (2 : I) 16) ![48, 48, 32, 32] isoSub26_38_17
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 48, 32, 32] : IV) (2 : I) 16 = ![48, 48, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_38_8_ok
  · have eq : Function.update (![32, 32, 0, 0] : IV) (2 : I) 16 = ![32, 32, 16, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_38_17_ok

def isoLeaf26_4 : GridTree := .leaf (some (0 : M)) ![1, 1, 0, 1, 1, 1]
theorem isoLeaf26_4_ok : tree7 strictRay26 (1 : ℤ) ![32, 48, 0, 0] ![48, 64, 16, 32] isoLeaf26_4 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 48, 0, 0] ![48, 64, 16, 32] (some (0 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def isoLeaf26_3 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_3_ok : tree7 strictRay26 (1 : ℤ) ![32, 48, 16, 0] ![48, 64, 32, 32] isoLeaf26_3 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 48, 16, 0] ![48, 64, 32, 32] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_38_21 : GridTree := .split 2 16 isoLeaf26_4 isoLeaf26_3
theorem isoSub26_38_21_ok : tree7 strictRay26 (1 : ℤ) ![32, 48, 0, 0] ![48, 64, 32, 32] isoSub26_38_21 := by
  change (![32, 48, 0, 0] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![48, 64, 32, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 48, 0, 0] (Function.update ![48, 64, 32, 32] (2 : I) 16) isoLeaf26_4 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 48, 0, 0] (2 : I) 16) ![48, 64, 32, 32] isoLeaf26_3
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 64, 32, 32] : IV) (2 : I) 16 = ![48, 64, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_4_ok
  · have eq : Function.update (![32, 48, 0, 0] : IV) (2 : I) 16 = ![32, 48, 16, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_3_ok

def isoSub26_38_22 : GridTree := .split 1 48 isoSub26_38_18 isoSub26_38_21
theorem isoSub26_38_22_ok : tree7 strictRay26 (1 : ℤ) ![32, 32, 0, 0] ![48, 64, 32, 32] isoSub26_38_22 := by
  change (![32, 32, 0, 0] : IV) (1 : I) ≤ 48 ∧ 48 ≤ (![48, 64, 32, 32] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 32, 0, 0] (Function.update ![48, 64, 32, 32] (1 : I) 48) isoSub26_38_18 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 32, 0, 0] (1 : I) 48) ![48, 64, 32, 32] isoSub26_38_21
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 64, 32, 32] : IV) (1 : I) 48 = ![48, 48, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_38_18_ok
  · have eq : Function.update (![32, 32, 0, 0] : IV) (1 : I) 48 = ![32, 48, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_38_21_ok

def isoLeaf26_2 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_2_ok : tree7 strictRay26 (1 : ℤ) ![48, 32, 0, 0] ![64, 64, 32, 32] isoLeaf26_2 := by
  change leaf7 strictRay26 (1 : ℤ) ![48, 32, 0, 0] ![64, 64, 32, 32] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_38_24 : GridTree := .split 0 48 isoSub26_38_22 isoLeaf26_2
theorem isoSub26_38_24_ok : tree7 strictRay26 (1 : ℤ) ![32, 32, 0, 0] ![64, 64, 32, 32] isoSub26_38_24 := by
  change (![32, 32, 0, 0] : IV) (0 : I) ≤ 48 ∧ 48 ≤ (![64, 64, 32, 32] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 32, 0, 0] (Function.update ![64, 64, 32, 32] (0 : I) 48) isoSub26_38_22 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 32, 0, 0] (0 : I) 48) ![64, 64, 32, 32] isoLeaf26_2
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 32, 32] : IV) (0 : I) 48 = ![48, 64, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_38_22_ok
  · have eq : Function.update (![32, 32, 0, 0] : IV) (0 : I) 48 = ![48, 32, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_2_ok

def isoLeaf26_1 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_1_ok : tree7 strictRay26 (1 : ℤ) ![32, 32, 0, 32] ![64, 64, 32, 64] isoLeaf26_1 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 32, 0, 32] ![64, 64, 32, 64] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_38_26 : GridTree := .split 3 32 isoSub26_38_24 isoLeaf26_1
theorem isoSub26_38_26_ok : tree7 strictRay26 (1 : ℤ) ![32, 32, 0, 0] ![64, 64, 32, 64] isoSub26_38_26 := by
  change (![32, 32, 0, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 32, 64] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 32, 0, 0] (Function.update ![64, 64, 32, 64] (3 : I) 32) isoSub26_38_24 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 32, 0, 0] (3 : I) 32) ![64, 64, 32, 64] isoLeaf26_1
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 32, 64] : IV) (3 : I) 32 = ![64, 64, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_38_24_ok
  · have eq : Function.update (![32, 32, 0, 0] : IV) (3 : I) 32 = ![32, 32, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_1_ok

end MathProofs.ConcaveCoverage.Box
