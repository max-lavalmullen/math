import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_37 : GridTree := .leaf (some (3 : M)) ![1, 1, 1, 1, 0, 1]
theorem isoLeaf26_37_ok : tree7 strictRay26 (1 : ℤ) ![32, 0, 0, 32] ![48, 16, 16, 64] isoLeaf26_37 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 0, 0, 32] ![48, 16, 16, 64] (some (3 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def isoLeaf26_36 : GridTree := .leaf (some (5 : M)) ![1, 1, 1, 1, 0, 1]
theorem isoLeaf26_36_ok : tree7 strictRay26 (1 : ℤ) ![32, 0, 16, 32] ![40, 8, 32, 48] isoLeaf26_36 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 0, 16, 32] ![40, 8, 32, 48] (some (5 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def isoLeaf26_35 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_35_ok : tree7 strictRay26 (1 : ℤ) ![32, 8, 16, 32] ![40, 16, 32, 48] isoLeaf26_35 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 8, 16, 32] ![40, 16, 32, 48] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_36_3 : GridTree := .split 1 8 isoLeaf26_36 isoLeaf26_35
theorem isoSub26_36_3_ok : tree7 strictRay26 (1 : ℤ) ![32, 0, 16, 32] ![40, 16, 32, 48] isoSub26_36_3 := by
  change (![32, 0, 16, 32] : IV) (1 : I) ≤ 8 ∧ 8 ≤ (![40, 16, 32, 48] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 0, 16, 32] (Function.update ![40, 16, 32, 48] (1 : I) 8) isoLeaf26_36 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 0, 16, 32] (1 : I) 8) ![40, 16, 32, 48] isoLeaf26_35
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 16, 32, 48] : IV) (1 : I) 8 = ![40, 8, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_36_ok
  · have eq : Function.update (![32, 0, 16, 32] : IV) (1 : I) 8 = ![32, 8, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_35_ok

def isoLeaf26_34 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_34_ok : tree7 strictRay26 (1 : ℤ) ![40, 0, 16, 32] ![48, 16, 32, 48] isoLeaf26_34 := by
  change leaf7 strictRay26 (1 : ℤ) ![40, 0, 16, 32] ![48, 16, 32, 48] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_36_5 : GridTree := .split 0 40 isoSub26_36_3 isoLeaf26_34
theorem isoSub26_36_5_ok : tree7 strictRay26 (1 : ℤ) ![32, 0, 16, 32] ![48, 16, 32, 48] isoSub26_36_5 := by
  change (![32, 0, 16, 32] : IV) (0 : I) ≤ 40 ∧ 40 ≤ (![48, 16, 32, 48] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 0, 16, 32] (Function.update ![48, 16, 32, 48] (0 : I) 40) isoSub26_36_3 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 0, 16, 32] (0 : I) 40) ![48, 16, 32, 48] isoLeaf26_34
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 16, 32, 48] : IV) (0 : I) 40 = ![40, 16, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_36_3_ok
  · have eq : Function.update (![32, 0, 16, 32] : IV) (0 : I) 40 = ![40, 0, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_34_ok

def isoLeaf26_33 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 1, 0, 1]
theorem isoLeaf26_33_ok : tree7 strictRay26 (1 : ℤ) ![32, 0, 16, 48] ![48, 16, 32, 64] isoLeaf26_33 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 0, 16, 48] ![48, 16, 32, 64] (some (0 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def isoSub26_36_7 : GridTree := .split 3 48 isoSub26_36_5 isoLeaf26_33
theorem isoSub26_36_7_ok : tree7 strictRay26 (1 : ℤ) ![32, 0, 16, 32] ![48, 16, 32, 64] isoSub26_36_7 := by
  change (![32, 0, 16, 32] : IV) (3 : I) ≤ 48 ∧ 48 ≤ (![48, 16, 32, 64] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 0, 16, 32] (Function.update ![48, 16, 32, 64] (3 : I) 48) isoSub26_36_5 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 0, 16, 32] (3 : I) 48) ![48, 16, 32, 64] isoLeaf26_33
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 16, 32, 64] : IV) (3 : I) 48 = ![48, 16, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_36_5_ok
  · have eq : Function.update (![32, 0, 16, 32] : IV) (3 : I) 48 = ![32, 0, 16, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_33_ok

def isoSub26_36_8 : GridTree := .split 2 16 isoLeaf26_37 isoSub26_36_7
theorem isoSub26_36_8_ok : tree7 strictRay26 (1 : ℤ) ![32, 0, 0, 32] ![48, 16, 32, 64] isoSub26_36_8 := by
  change (![32, 0, 0, 32] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![48, 16, 32, 64] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 0, 0, 32] (Function.update ![48, 16, 32, 64] (2 : I) 16) isoLeaf26_37 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 0, 0, 32] (2 : I) 16) ![48, 16, 32, 64] isoSub26_36_7
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 16, 32, 64] : IV) (2 : I) 16 = ![48, 16, 16, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_37_ok
  · have eq : Function.update (![32, 0, 0, 32] : IV) (2 : I) 16 = ![32, 0, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_36_7_ok

def isoLeaf26_32 : GridTree := .leaf (some (3 : M)) ![1, 1, 1, 1, 0, 1]
theorem isoLeaf26_32_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 0, 32] ![40, 24, 16, 48] isoLeaf26_32 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 16, 0, 32] ![40, 24, 16, 48] (some (3 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def isoLeaf26_31 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_31_ok : tree7 strictRay26 (1 : ℤ) ![32, 24, 0, 32] ![40, 32, 16, 48] isoLeaf26_31 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 24, 0, 32] ![40, 32, 16, 48] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_36_11 : GridTree := .split 1 24 isoLeaf26_32 isoLeaf26_31
theorem isoSub26_36_11_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 0, 32] ![40, 32, 16, 48] isoSub26_36_11 := by
  change (![32, 16, 0, 32] : IV) (1 : I) ≤ 24 ∧ 24 ≤ (![40, 32, 16, 48] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 16, 0, 32] (Function.update ![40, 32, 16, 48] (1 : I) 24) isoLeaf26_32 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 16, 0, 32] (1 : I) 24) ![40, 32, 16, 48] isoLeaf26_31
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 32, 16, 48] : IV) (1 : I) 24 = ![40, 24, 16, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_32_ok
  · have eq : Function.update (![32, 16, 0, 32] : IV) (1 : I) 24 = ![32, 24, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_31_ok

def isoLeaf26_30 : GridTree := .leaf (some (3 : M)) ![1, 1, 1, 1, 0, 1]
theorem isoLeaf26_30_ok : tree7 strictRay26 (1 : ℤ) ![40, 16, 0, 32] ![48, 32, 16, 48] isoLeaf26_30 := by
  change leaf7 strictRay26 (1 : ℤ) ![40, 16, 0, 32] ![48, 32, 16, 48] (some (3 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def isoSub26_36_13 : GridTree := .split 0 40 isoSub26_36_11 isoLeaf26_30
theorem isoSub26_36_13_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 0, 32] ![48, 32, 16, 48] isoSub26_36_13 := by
  change (![32, 16, 0, 32] : IV) (0 : I) ≤ 40 ∧ 40 ≤ (![48, 32, 16, 48] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 16, 0, 32] (Function.update ![48, 32, 16, 48] (0 : I) 40) isoSub26_36_11 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 16, 0, 32] (0 : I) 40) ![48, 32, 16, 48] isoLeaf26_30
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 16, 48] : IV) (0 : I) 40 = ![40, 32, 16, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_36_11_ok
  · have eq : Function.update (![32, 16, 0, 32] : IV) (0 : I) 40 = ![40, 16, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_30_ok

def isoLeaf26_29 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 1, 0, 1]
theorem isoLeaf26_29_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 0, 48] ![48, 32, 16, 64] isoLeaf26_29 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 16, 0, 48] ![48, 32, 16, 64] (some (0 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def isoSub26_36_15 : GridTree := .split 3 48 isoSub26_36_13 isoLeaf26_29
theorem isoSub26_36_15_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 0, 32] ![48, 32, 16, 64] isoSub26_36_15 := by
  change (![32, 16, 0, 32] : IV) (3 : I) ≤ 48 ∧ 48 ≤ (![48, 32, 16, 64] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 16, 0, 32] (Function.update ![48, 32, 16, 64] (3 : I) 48) isoSub26_36_13 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 16, 0, 32] (3 : I) 48) ![48, 32, 16, 64] isoLeaf26_29
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 16, 64] : IV) (3 : I) 48 = ![48, 32, 16, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_36_13_ok
  · have eq : Function.update (![32, 16, 0, 32] : IV) (3 : I) 48 = ![32, 16, 0, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_29_ok

def isoLeaf26_28 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_28_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 16, 32] ![48, 32, 32, 64] isoLeaf26_28 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 16, 16, 32] ![48, 32, 32, 64] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_36_17 : GridTree := .split 2 16 isoSub26_36_15 isoLeaf26_28
theorem isoSub26_36_17_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 0, 32] ![48, 32, 32, 64] isoSub26_36_17 := by
  change (![32, 16, 0, 32] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![48, 32, 32, 64] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 16, 0, 32] (Function.update ![48, 32, 32, 64] (2 : I) 16) isoSub26_36_15 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 16, 0, 32] (2 : I) 16) ![48, 32, 32, 64] isoLeaf26_28
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 32, 64] : IV) (2 : I) 16 = ![48, 32, 16, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_36_15_ok
  · have eq : Function.update (![32, 16, 0, 32] : IV) (2 : I) 16 = ![32, 16, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_28_ok

def isoSub26_36_18 : GridTree := .split 1 16 isoSub26_36_8 isoSub26_36_17
theorem isoSub26_36_18_ok : tree7 strictRay26 (1 : ℤ) ![32, 0, 0, 32] ![48, 32, 32, 64] isoSub26_36_18 := by
  change (![32, 0, 0, 32] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![48, 32, 32, 64] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 0, 0, 32] (Function.update ![48, 32, 32, 64] (1 : I) 16) isoSub26_36_8 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 0, 0, 32] (1 : I) 16) ![48, 32, 32, 64] isoSub26_36_17
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 32, 64] : IV) (1 : I) 16 = ![48, 16, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_36_8_ok
  · have eq : Function.update (![32, 0, 0, 32] : IV) (1 : I) 16 = ![32, 16, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_36_17_ok

def isoLeaf26_27 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_27_ok : tree7 strictRay26 (1 : ℤ) ![48, 0, 0, 32] ![64, 32, 32, 64] isoLeaf26_27 := by
  change leaf7 strictRay26 (1 : ℤ) ![48, 0, 0, 32] ![64, 32, 32, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_36_20 : GridTree := .split 0 48 isoSub26_36_18 isoLeaf26_27
theorem isoSub26_36_20_ok : tree7 strictRay26 (1 : ℤ) ![32, 0, 0, 32] ![64, 32, 32, 64] isoSub26_36_20 := by
  change (![32, 0, 0, 32] : IV) (0 : I) ≤ 48 ∧ 48 ≤ (![64, 32, 32, 64] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 0, 0, 32] (Function.update ![64, 32, 32, 64] (0 : I) 48) isoSub26_36_18 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 0, 0, 32] (0 : I) 48) ![64, 32, 32, 64] isoLeaf26_27
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 32, 64] : IV) (0 : I) 48 = ![48, 32, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_36_18_ok
  · have eq : Function.update (![32, 0, 0, 32] : IV) (0 : I) 48 = ![48, 0, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_27_ok

end MathProofs.ConcaveCoverage.Box
