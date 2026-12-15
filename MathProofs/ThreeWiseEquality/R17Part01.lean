import MathProofs.ThreeWiseEquality.Ray17

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf17_34 : GridTree := .leaf (some (3 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf17_34_ok : tree7 strictRay17 (1 : ℤ) ![0, 32, 0, 0] ![32, 64, 32, 32] isoLeaf17_34 := by
  change leaf7 strictRay17 (1 : ℤ) ![0, 32, 0, 0] ![32, 64, 32, 32] (some (3 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf17_33 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf17_33_ok : tree7 strictRay17 (1 : ℤ) ![0, 32, 0, 32] ![16, 64, 32, 64] isoLeaf17_33 := by
  change leaf7 strictRay17 (1 : ℤ) ![0, 32, 0, 32] ![16, 64, 32, 64] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf17_32 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf17_32_ok : tree7 strictRay17 (1 : ℤ) ![16, 32, 0, 32] ![32, 48, 16, 64] isoLeaf17_32 := by
  change leaf7 strictRay17 (1 : ℤ) ![16, 32, 0, 32] ![32, 48, 16, 64] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf17_31 : GridTree := .leaf (some (3 : M)) ![1, 1, 1, 0, 0, 1]
theorem isoLeaf17_31_ok : tree7 strictRay17 (1 : ℤ) ![16, 32, 16, 32] ![32, 48, 32, 64] isoLeaf17_31 := by
  change leaf7 strictRay17 (1 : ℤ) ![16, 32, 16, 32] ![32, 48, 32, 64] (some (3 : M)) ![1, 1, 1, 0, 0, 1]
  decide +kernel

def isoSub17_1_4 : GridTree := .split 2 16 isoLeaf17_32 isoLeaf17_31
theorem isoSub17_1_4_ok : tree7 strictRay17 (1 : ℤ) ![16, 32, 0, 32] ![32, 48, 32, 64] isoSub17_1_4 := by
  change (![16, 32, 0, 32] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![32, 48, 32, 64] : IV) (2 : I) ∧
    tree7 strictRay17 (1 : ℤ) ![16, 32, 0, 32] (Function.update ![32, 48, 32, 64] (2 : I) 16) isoLeaf17_32 ∧
    tree7 strictRay17 (1 : ℤ) (Function.update ![16, 32, 0, 32] (2 : I) 16) ![32, 48, 32, 64] isoLeaf17_31
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 32, 64] : IV) (2 : I) 16 = ![32, 48, 16, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf17_32_ok
  · have eq : Function.update (![16, 32, 0, 32] : IV) (2 : I) 16 = ![16, 32, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf17_31_ok

def isoLeaf17_30 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf17_30_ok : tree7 strictRay17 (1 : ℤ) ![16, 48, 0, 32] ![32, 64, 32, 64] isoLeaf17_30 := by
  change leaf7 strictRay17 (1 : ℤ) ![16, 48, 0, 32] ![32, 64, 32, 64] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub17_1_6 : GridTree := .split 1 48 isoSub17_1_4 isoLeaf17_30
theorem isoSub17_1_6_ok : tree7 strictRay17 (1 : ℤ) ![16, 32, 0, 32] ![32, 64, 32, 64] isoSub17_1_6 := by
  change (![16, 32, 0, 32] : IV) (1 : I) ≤ 48 ∧ 48 ≤ (![32, 64, 32, 64] : IV) (1 : I) ∧
    tree7 strictRay17 (1 : ℤ) ![16, 32, 0, 32] (Function.update ![32, 64, 32, 64] (1 : I) 48) isoSub17_1_4 ∧
    tree7 strictRay17 (1 : ℤ) (Function.update ![16, 32, 0, 32] (1 : I) 48) ![32, 64, 32, 64] isoLeaf17_30
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 32, 64] : IV) (1 : I) 48 = ![32, 48, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub17_1_4_ok
  · have eq : Function.update (![16, 32, 0, 32] : IV) (1 : I) 48 = ![16, 48, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf17_30_ok

def isoSub17_1_7 : GridTree := .split 0 16 isoLeaf17_33 isoSub17_1_6
theorem isoSub17_1_7_ok : tree7 strictRay17 (1 : ℤ) ![0, 32, 0, 32] ![32, 64, 32, 64] isoSub17_1_7 := by
  change (![0, 32, 0, 32] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 64, 32, 64] : IV) (0 : I) ∧
    tree7 strictRay17 (1 : ℤ) ![0, 32, 0, 32] (Function.update ![32, 64, 32, 64] (0 : I) 16) isoLeaf17_33 ∧
    tree7 strictRay17 (1 : ℤ) (Function.update ![0, 32, 0, 32] (0 : I) 16) ![32, 64, 32, 64] isoSub17_1_6
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 32, 64] : IV) (0 : I) 16 = ![16, 64, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf17_33_ok
  · have eq : Function.update (![0, 32, 0, 32] : IV) (0 : I) 16 = ![16, 32, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub17_1_6_ok

def isoSub17_1_8 : GridTree := .split 3 32 isoLeaf17_34 isoSub17_1_7
theorem isoSub17_1_8_ok : tree7 strictRay17 (1 : ℤ) ![0, 32, 0, 0] ![32, 64, 32, 64] isoSub17_1_8 := by
  change (![0, 32, 0, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![32, 64, 32, 64] : IV) (3 : I) ∧
    tree7 strictRay17 (1 : ℤ) ![0, 32, 0, 0] (Function.update ![32, 64, 32, 64] (3 : I) 32) isoLeaf17_34 ∧
    tree7 strictRay17 (1 : ℤ) (Function.update ![0, 32, 0, 0] (3 : I) 32) ![32, 64, 32, 64] isoSub17_1_7
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 32, 64] : IV) (3 : I) 32 = ![32, 64, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf17_34_ok
  · have eq : Function.update (![0, 32, 0, 0] : IV) (3 : I) 32 = ![0, 32, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub17_1_7_ok

def isoLeaf17_29 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf17_29_ok : tree7 strictRay17 (1 : ℤ) ![0, 32, 32, 0] ![16, 64, 64, 32] isoLeaf17_29 := by
  change leaf7 strictRay17 (1 : ℤ) ![0, 32, 32, 0] ![16, 64, 64, 32] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf17_28 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf17_28_ok : tree7 strictRay17 (1 : ℤ) ![16, 32, 32, 0] ![32, 48, 48, 32] isoLeaf17_28 := by
  change leaf7 strictRay17 (1 : ℤ) ![16, 32, 32, 0] ![32, 48, 48, 32] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf17_27 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 0, 0, 1]
theorem isoLeaf17_27_ok : tree7 strictRay17 (1 : ℤ) ![16, 32, 48, 0] ![32, 48, 64, 32] isoLeaf17_27 := by
  change leaf7 strictRay17 (1 : ℤ) ![16, 32, 48, 0] ![32, 48, 64, 32] (some (0 : M)) ![1, 1, 1, 0, 0, 1]
  decide +kernel

def isoSub17_1_12 : GridTree := .split 2 48 isoLeaf17_28 isoLeaf17_27
theorem isoSub17_1_12_ok : tree7 strictRay17 (1 : ℤ) ![16, 32, 32, 0] ![32, 48, 64, 32] isoSub17_1_12 := by
  change (![16, 32, 32, 0] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![32, 48, 64, 32] : IV) (2 : I) ∧
    tree7 strictRay17 (1 : ℤ) ![16, 32, 32, 0] (Function.update ![32, 48, 64, 32] (2 : I) 48) isoLeaf17_28 ∧
    tree7 strictRay17 (1 : ℤ) (Function.update ![16, 32, 32, 0] (2 : I) 48) ![32, 48, 64, 32] isoLeaf17_27
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 64, 32] : IV) (2 : I) 48 = ![32, 48, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf17_28_ok
  · have eq : Function.update (![16, 32, 32, 0] : IV) (2 : I) 48 = ![16, 32, 48, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf17_27_ok

def isoLeaf17_26 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf17_26_ok : tree7 strictRay17 (1 : ℤ) ![16, 48, 32, 0] ![32, 64, 64, 32] isoLeaf17_26 := by
  change leaf7 strictRay17 (1 : ℤ) ![16, 48, 32, 0] ![32, 64, 64, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub17_1_14 : GridTree := .split 1 48 isoSub17_1_12 isoLeaf17_26
theorem isoSub17_1_14_ok : tree7 strictRay17 (1 : ℤ) ![16, 32, 32, 0] ![32, 64, 64, 32] isoSub17_1_14 := by
  change (![16, 32, 32, 0] : IV) (1 : I) ≤ 48 ∧ 48 ≤ (![32, 64, 64, 32] : IV) (1 : I) ∧
    tree7 strictRay17 (1 : ℤ) ![16, 32, 32, 0] (Function.update ![32, 64, 64, 32] (1 : I) 48) isoSub17_1_12 ∧
    tree7 strictRay17 (1 : ℤ) (Function.update ![16, 32, 32, 0] (1 : I) 48) ![32, 64, 64, 32] isoLeaf17_26
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 32] : IV) (1 : I) 48 = ![32, 48, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub17_1_12_ok
  · have eq : Function.update (![16, 32, 32, 0] : IV) (1 : I) 48 = ![16, 48, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf17_26_ok

def isoSub17_1_15 : GridTree := .split 0 16 isoLeaf17_29 isoSub17_1_14
theorem isoSub17_1_15_ok : tree7 strictRay17 (1 : ℤ) ![0, 32, 32, 0] ![32, 64, 64, 32] isoSub17_1_15 := by
  change (![0, 32, 32, 0] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 64, 64, 32] : IV) (0 : I) ∧
    tree7 strictRay17 (1 : ℤ) ![0, 32, 32, 0] (Function.update ![32, 64, 64, 32] (0 : I) 16) isoLeaf17_29 ∧
    tree7 strictRay17 (1 : ℤ) (Function.update ![0, 32, 32, 0] (0 : I) 16) ![32, 64, 64, 32] isoSub17_1_14
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 32] : IV) (0 : I) 16 = ![16, 64, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf17_29_ok
  · have eq : Function.update (![0, 32, 32, 0] : IV) (0 : I) 16 = ![16, 32, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub17_1_14_ok

def isoLeaf17_25 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 0, 0, 1]
theorem isoLeaf17_25_ok : tree7 strictRay17 (1 : ℤ) ![0, 32, 32, 32] ![32, 64, 64, 64] isoLeaf17_25 := by
  change leaf7 strictRay17 (1 : ℤ) ![0, 32, 32, 32] ![32, 64, 64, 64] (some (0 : M)) ![1, 1, 1, 0, 0, 1]
  decide +kernel

def isoSub17_1_17 : GridTree := .split 3 32 isoSub17_1_15 isoLeaf17_25
theorem isoSub17_1_17_ok : tree7 strictRay17 (1 : ℤ) ![0, 32, 32, 0] ![32, 64, 64, 64] isoSub17_1_17 := by
  change (![0, 32, 32, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![32, 64, 64, 64] : IV) (3 : I) ∧
    tree7 strictRay17 (1 : ℤ) ![0, 32, 32, 0] (Function.update ![32, 64, 64, 64] (3 : I) 32) isoSub17_1_15 ∧
    tree7 strictRay17 (1 : ℤ) (Function.update ![0, 32, 32, 0] (3 : I) 32) ![32, 64, 64, 64] isoLeaf17_25
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 64] : IV) (3 : I) 32 = ![32, 64, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub17_1_15_ok
  · have eq : Function.update (![0, 32, 32, 0] : IV) (3 : I) 32 = ![0, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf17_25_ok

def isoSub17_1_18 : GridTree := .split 2 32 isoSub17_1_8 isoSub17_1_17
theorem isoSub17_1_18_ok : tree7 strictRay17 (1 : ℤ) ![0, 32, 0, 0] ![32, 64, 64, 64] isoSub17_1_18 := by
  change (![0, 32, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![32, 64, 64, 64] : IV) (2 : I) ∧
    tree7 strictRay17 (1 : ℤ) ![0, 32, 0, 0] (Function.update ![32, 64, 64, 64] (2 : I) 32) isoSub17_1_8 ∧
    tree7 strictRay17 (1 : ℤ) (Function.update ![0, 32, 0, 0] (2 : I) 32) ![32, 64, 64, 64] isoSub17_1_17
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 64] : IV) (2 : I) 32 = ![32, 64, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub17_1_8_ok
  · have eq : Function.update (![0, 32, 0, 0] : IV) (2 : I) 32 = ![0, 32, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub17_1_17_ok

end MathProofs.ConcaveCoverage.Box
