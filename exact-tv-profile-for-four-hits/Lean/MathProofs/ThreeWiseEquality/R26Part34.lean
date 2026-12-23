import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_46 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_46_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 16, 16] ![36, 20, 24, 24] isoLeaf26_46 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 16, 16, 16] ![36, 20, 24, 24] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_45 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_45_ok : tree7 strictRay26 (1 : ℤ) ![32, 20, 16, 16] ![36, 24, 20, 24] isoLeaf26_45 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 20, 16, 16] ![36, 24, 20, 24] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_44 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_44_ok : tree7 strictRay26 (1 : ℤ) ![32, 20, 20, 16] ![36, 24, 24, 24] isoLeaf26_44 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 20, 20, 16] ![36, 24, 24, 24] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_34_3 : GridTree := .split 2 20 isoLeaf26_45 isoLeaf26_44
theorem isoSub26_34_3_ok : tree7 strictRay26 (1 : ℤ) ![32, 20, 16, 16] ![36, 24, 24, 24] isoSub26_34_3 := by
  change (![32, 20, 16, 16] : IV) (2 : I) ≤ 20 ∧ 20 ≤ (![36, 24, 24, 24] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 20, 16, 16] (Function.update ![36, 24, 24, 24] (2 : I) 20) isoLeaf26_45 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 20, 16, 16] (2 : I) 20) ![36, 24, 24, 24] isoLeaf26_44
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![36, 24, 24, 24] : IV) (2 : I) 20 = ![36, 24, 20, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_45_ok
  · have eq : Function.update (![32, 20, 16, 16] : IV) (2 : I) 20 = ![32, 20, 20, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_44_ok

def isoSub26_34_4 : GridTree := .split 1 20 isoLeaf26_46 isoSub26_34_3
theorem isoSub26_34_4_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 16, 16] ![36, 24, 24, 24] isoSub26_34_4 := by
  change (![32, 16, 16, 16] : IV) (1 : I) ≤ 20 ∧ 20 ≤ (![36, 24, 24, 24] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 16, 16, 16] (Function.update ![36, 24, 24, 24] (1 : I) 20) isoLeaf26_46 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 16, 16, 16] (1 : I) 20) ![36, 24, 24, 24] isoSub26_34_3
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![36, 24, 24, 24] : IV) (1 : I) 20 = ![36, 20, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_46_ok
  · have eq : Function.update (![32, 16, 16, 16] : IV) (1 : I) 20 = ![32, 20, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_34_3_ok

def isoLeaf26_43 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_43_ok : tree7 strictRay26 (1 : ℤ) ![36, 16, 16, 16] ![40, 24, 24, 24] isoLeaf26_43 := by
  change leaf7 strictRay26 (1 : ℤ) ![36, 16, 16, 16] ![40, 24, 24, 24] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_34_6 : GridTree := .split 0 36 isoSub26_34_4 isoLeaf26_43
theorem isoSub26_34_6_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 16, 16] ![40, 24, 24, 24] isoSub26_34_6 := by
  change (![32, 16, 16, 16] : IV) (0 : I) ≤ 36 ∧ 36 ≤ (![40, 24, 24, 24] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 16, 16, 16] (Function.update ![40, 24, 24, 24] (0 : I) 36) isoSub26_34_4 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 16, 16, 16] (0 : I) 36) ![40, 24, 24, 24] isoLeaf26_43
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 24, 24, 24] : IV) (0 : I) 36 = ![36, 24, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_34_4_ok
  · have eq : Function.update (![32, 16, 16, 16] : IV) (0 : I) 36 = ![36, 16, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_43_ok

def isoLeaf26_42 : GridTree := .leaf (some (6 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_42_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 16, 24] ![40, 24, 24, 32] isoLeaf26_42 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 16, 16, 24] ![40, 24, 24, 32] (some (6 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_34_8 : GridTree := .split 3 24 isoSub26_34_6 isoLeaf26_42
theorem isoSub26_34_8_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 16, 16] ![40, 24, 24, 32] isoSub26_34_8 := by
  change (![32, 16, 16, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![40, 24, 24, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 16, 16, 16] (Function.update ![40, 24, 24, 32] (3 : I) 24) isoSub26_34_6 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 16, 16, 16] (3 : I) 24) ![40, 24, 24, 32] isoLeaf26_42
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 24, 24, 32] : IV) (3 : I) 24 = ![40, 24, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_34_6_ok
  · have eq : Function.update (![32, 16, 16, 16] : IV) (3 : I) 24 = ![32, 16, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_42_ok

def isoLeaf26_41 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_41_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 24, 16] ![40, 24, 32, 32] isoLeaf26_41 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 16, 24, 16] ![40, 24, 32, 32] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_34_10 : GridTree := .split 2 24 isoSub26_34_8 isoLeaf26_41
theorem isoSub26_34_10_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 16, 16] ![40, 24, 32, 32] isoSub26_34_10 := by
  change (![32, 16, 16, 16] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![40, 24, 32, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 16, 16, 16] (Function.update ![40, 24, 32, 32] (2 : I) 24) isoSub26_34_8 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 16, 16, 16] (2 : I) 24) ![40, 24, 32, 32] isoLeaf26_41
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 24, 32, 32] : IV) (2 : I) 24 = ![40, 24, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_34_8_ok
  · have eq : Function.update (![32, 16, 16, 16] : IV) (2 : I) 24 = ![32, 16, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_41_ok

def isoLeaf26_40 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_40_ok : tree7 strictRay26 (1 : ℤ) ![32, 24, 16, 16] ![40, 32, 32, 32] isoLeaf26_40 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 24, 16, 16] ![40, 32, 32, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_34_12 : GridTree := .split 1 24 isoSub26_34_10 isoLeaf26_40
theorem isoSub26_34_12_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 16, 16] ![40, 32, 32, 32] isoSub26_34_12 := by
  change (![32, 16, 16, 16] : IV) (1 : I) ≤ 24 ∧ 24 ≤ (![40, 32, 32, 32] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 16, 16, 16] (Function.update ![40, 32, 32, 32] (1 : I) 24) isoSub26_34_10 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 16, 16, 16] (1 : I) 24) ![40, 32, 32, 32] isoLeaf26_40
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![40, 32, 32, 32] : IV) (1 : I) 24 = ![40, 24, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_34_10_ok
  · have eq : Function.update (![32, 16, 16, 16] : IV) (1 : I) 24 = ![32, 24, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_40_ok

def isoLeaf26_39 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_39_ok : tree7 strictRay26 (1 : ℤ) ![40, 16, 16, 16] ![48, 32, 32, 32] isoLeaf26_39 := by
  change leaf7 strictRay26 (1 : ℤ) ![40, 16, 16, 16] ![48, 32, 32, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_34_14 : GridTree := .split 0 40 isoSub26_34_12 isoLeaf26_39
theorem isoSub26_34_14_ok : tree7 strictRay26 (1 : ℤ) ![32, 16, 16, 16] ![48, 32, 32, 32] isoSub26_34_14 := by
  change (![32, 16, 16, 16] : IV) (0 : I) ≤ 40 ∧ 40 ≤ (![48, 32, 32, 32] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 16, 16, 16] (Function.update ![48, 32, 32, 32] (0 : I) 40) isoSub26_34_12 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 16, 16, 16] (0 : I) 40) ![48, 32, 32, 32] isoLeaf26_39
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 32, 32] : IV) (0 : I) 40 = ![40, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_34_12_ok
  · have eq : Function.update (![32, 16, 16, 16] : IV) (0 : I) 40 = ![40, 16, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_39_ok

end MathProofs.ConcaveCoverage.Box
