import MathProofs.ThreeWiseEquality.Ray17

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf17_24 : GridTree := .leaf (some (3 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf17_24_ok : tree7 strictRay17 (1 : ℤ) ![32, 0, 0, 0] ![64, 32, 32, 32] isoLeaf17_24 := by
  change leaf7 strictRay17 (1 : ℤ) ![32, 0, 0, 0] ![64, 32, 32, 32] (some (3 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf17_23 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf17_23_ok : tree7 strictRay17 (1 : ℤ) ![32, 0, 0, 32] ![48, 16, 32, 64] isoLeaf17_23 := by
  change leaf7 strictRay17 (1 : ℤ) ![32, 0, 0, 32] ![48, 16, 32, 64] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf17_22 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf17_22_ok : tree7 strictRay17 (1 : ℤ) ![32, 16, 0, 32] ![48, 32, 16, 64] isoLeaf17_22 := by
  change leaf7 strictRay17 (1 : ℤ) ![32, 16, 0, 32] ![48, 32, 16, 64] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf17_21 : GridTree := .leaf (some (3 : M)) ![1, 1, 1, 0, 0, 1]
theorem isoLeaf17_21_ok : tree7 strictRay17 (1 : ℤ) ![32, 16, 16, 32] ![48, 32, 32, 64] isoLeaf17_21 := by
  change leaf7 strictRay17 (1 : ℤ) ![32, 16, 16, 32] ![48, 32, 32, 64] (some (3 : M)) ![1, 1, 1, 0, 0, 1]
  decide +kernel

def isoSub17_2_4 : GridTree := .split 2 16 isoLeaf17_22 isoLeaf17_21
theorem isoSub17_2_4_ok : tree7 strictRay17 (1 : ℤ) ![32, 16, 0, 32] ![48, 32, 32, 64] isoSub17_2_4 := by
  change (![32, 16, 0, 32] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![48, 32, 32, 64] : IV) (2 : I) ∧
    tree7 strictRay17 (1 : ℤ) ![32, 16, 0, 32] (Function.update ![48, 32, 32, 64] (2 : I) 16) isoLeaf17_22 ∧
    tree7 strictRay17 (1 : ℤ) (Function.update ![32, 16, 0, 32] (2 : I) 16) ![48, 32, 32, 64] isoLeaf17_21
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 32, 64] : IV) (2 : I) 16 = ![48, 32, 16, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf17_22_ok
  · have eq : Function.update (![32, 16, 0, 32] : IV) (2 : I) 16 = ![32, 16, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf17_21_ok

def isoSub17_2_5 : GridTree := .split 1 16 isoLeaf17_23 isoSub17_2_4
theorem isoSub17_2_5_ok : tree7 strictRay17 (1 : ℤ) ![32, 0, 0, 32] ![48, 32, 32, 64] isoSub17_2_5 := by
  change (![32, 0, 0, 32] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![48, 32, 32, 64] : IV) (1 : I) ∧
    tree7 strictRay17 (1 : ℤ) ![32, 0, 0, 32] (Function.update ![48, 32, 32, 64] (1 : I) 16) isoLeaf17_23 ∧
    tree7 strictRay17 (1 : ℤ) (Function.update ![32, 0, 0, 32] (1 : I) 16) ![48, 32, 32, 64] isoSub17_2_4
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 32, 64] : IV) (1 : I) 16 = ![48, 16, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf17_23_ok
  · have eq : Function.update (![32, 0, 0, 32] : IV) (1 : I) 16 = ![32, 16, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub17_2_4_ok

def isoLeaf17_20 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf17_20_ok : tree7 strictRay17 (1 : ℤ) ![48, 0, 0, 32] ![64, 16, 32, 64] isoLeaf17_20 := by
  change leaf7 strictRay17 (1 : ℤ) ![48, 0, 0, 32] ![64, 16, 32, 64] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf17_19 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf17_19_ok : tree7 strictRay17 (1 : ℤ) ![48, 16, 0, 32] ![64, 32, 32, 64] isoLeaf17_19 := by
  change leaf7 strictRay17 (1 : ℤ) ![48, 16, 0, 32] ![64, 32, 32, 64] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub17_2_8 : GridTree := .split 1 16 isoLeaf17_20 isoLeaf17_19
theorem isoSub17_2_8_ok : tree7 strictRay17 (1 : ℤ) ![48, 0, 0, 32] ![64, 32, 32, 64] isoSub17_2_8 := by
  change (![48, 0, 0, 32] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![64, 32, 32, 64] : IV) (1 : I) ∧
    tree7 strictRay17 (1 : ℤ) ![48, 0, 0, 32] (Function.update ![64, 32, 32, 64] (1 : I) 16) isoLeaf17_20 ∧
    tree7 strictRay17 (1 : ℤ) (Function.update ![48, 0, 0, 32] (1 : I) 16) ![64, 32, 32, 64] isoLeaf17_19
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 32, 64] : IV) (1 : I) 16 = ![64, 16, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf17_20_ok
  · have eq : Function.update (![48, 0, 0, 32] : IV) (1 : I) 16 = ![48, 16, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf17_19_ok

def isoSub17_2_9 : GridTree := .split 0 48 isoSub17_2_5 isoSub17_2_8
theorem isoSub17_2_9_ok : tree7 strictRay17 (1 : ℤ) ![32, 0, 0, 32] ![64, 32, 32, 64] isoSub17_2_9 := by
  change (![32, 0, 0, 32] : IV) (0 : I) ≤ 48 ∧ 48 ≤ (![64, 32, 32, 64] : IV) (0 : I) ∧
    tree7 strictRay17 (1 : ℤ) ![32, 0, 0, 32] (Function.update ![64, 32, 32, 64] (0 : I) 48) isoSub17_2_5 ∧
    tree7 strictRay17 (1 : ℤ) (Function.update ![32, 0, 0, 32] (0 : I) 48) ![64, 32, 32, 64] isoSub17_2_8
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 32, 64] : IV) (0 : I) 48 = ![48, 32, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub17_2_5_ok
  · have eq : Function.update (![32, 0, 0, 32] : IV) (0 : I) 48 = ![48, 0, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub17_2_8_ok

def isoSub17_2_10 : GridTree := .split 3 32 isoLeaf17_24 isoSub17_2_9
theorem isoSub17_2_10_ok : tree7 strictRay17 (1 : ℤ) ![32, 0, 0, 0] ![64, 32, 32, 64] isoSub17_2_10 := by
  change (![32, 0, 0, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![64, 32, 32, 64] : IV) (3 : I) ∧
    tree7 strictRay17 (1 : ℤ) ![32, 0, 0, 0] (Function.update ![64, 32, 32, 64] (3 : I) 32) isoLeaf17_24 ∧
    tree7 strictRay17 (1 : ℤ) (Function.update ![32, 0, 0, 0] (3 : I) 32) ![64, 32, 32, 64] isoSub17_2_9
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 32, 64] : IV) (3 : I) 32 = ![64, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf17_24_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (3 : I) 32 = ![32, 0, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub17_2_9_ok

def isoLeaf17_18 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf17_18_ok : tree7 strictRay17 (1 : ℤ) ![32, 0, 32, 0] ![48, 16, 64, 32] isoLeaf17_18 := by
  change leaf7 strictRay17 (1 : ℤ) ![32, 0, 32, 0] ![48, 16, 64, 32] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf17_17 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf17_17_ok : tree7 strictRay17 (1 : ℤ) ![32, 16, 32, 0] ![48, 32, 48, 32] isoLeaf17_17 := by
  change leaf7 strictRay17 (1 : ℤ) ![32, 16, 32, 0] ![48, 32, 48, 32] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf17_16 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 0, 0, 1]
theorem isoLeaf17_16_ok : tree7 strictRay17 (1 : ℤ) ![32, 16, 48, 0] ![48, 32, 64, 32] isoLeaf17_16 := by
  change leaf7 strictRay17 (1 : ℤ) ![32, 16, 48, 0] ![48, 32, 64, 32] (some (0 : M)) ![1, 1, 1, 0, 0, 1]
  decide +kernel

def isoSub17_2_14 : GridTree := .split 2 48 isoLeaf17_17 isoLeaf17_16
theorem isoSub17_2_14_ok : tree7 strictRay17 (1 : ℤ) ![32, 16, 32, 0] ![48, 32, 64, 32] isoSub17_2_14 := by
  change (![32, 16, 32, 0] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![48, 32, 64, 32] : IV) (2 : I) ∧
    tree7 strictRay17 (1 : ℤ) ![32, 16, 32, 0] (Function.update ![48, 32, 64, 32] (2 : I) 48) isoLeaf17_17 ∧
    tree7 strictRay17 (1 : ℤ) (Function.update ![32, 16, 32, 0] (2 : I) 48) ![48, 32, 64, 32] isoLeaf17_16
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 64, 32] : IV) (2 : I) 48 = ![48, 32, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf17_17_ok
  · have eq : Function.update (![32, 16, 32, 0] : IV) (2 : I) 48 = ![32, 16, 48, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf17_16_ok

def isoSub17_2_15 : GridTree := .split 1 16 isoLeaf17_18 isoSub17_2_14
theorem isoSub17_2_15_ok : tree7 strictRay17 (1 : ℤ) ![32, 0, 32, 0] ![48, 32, 64, 32] isoSub17_2_15 := by
  change (![32, 0, 32, 0] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![48, 32, 64, 32] : IV) (1 : I) ∧
    tree7 strictRay17 (1 : ℤ) ![32, 0, 32, 0] (Function.update ![48, 32, 64, 32] (1 : I) 16) isoLeaf17_18 ∧
    tree7 strictRay17 (1 : ℤ) (Function.update ![32, 0, 32, 0] (1 : I) 16) ![48, 32, 64, 32] isoSub17_2_14
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 64, 32] : IV) (1 : I) 16 = ![48, 16, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf17_18_ok
  · have eq : Function.update (![32, 0, 32, 0] : IV) (1 : I) 16 = ![32, 16, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub17_2_14_ok

def isoLeaf17_15 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf17_15_ok : tree7 strictRay17 (1 : ℤ) ![48, 0, 32, 0] ![64, 16, 64, 32] isoLeaf17_15 := by
  change leaf7 strictRay17 (1 : ℤ) ![48, 0, 32, 0] ![64, 16, 64, 32] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf17_14 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf17_14_ok : tree7 strictRay17 (1 : ℤ) ![48, 16, 32, 0] ![64, 32, 64, 32] isoLeaf17_14 := by
  change leaf7 strictRay17 (1 : ℤ) ![48, 16, 32, 0] ![64, 32, 64, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub17_2_18 : GridTree := .split 1 16 isoLeaf17_15 isoLeaf17_14
theorem isoSub17_2_18_ok : tree7 strictRay17 (1 : ℤ) ![48, 0, 32, 0] ![64, 32, 64, 32] isoSub17_2_18 := by
  change (![48, 0, 32, 0] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![64, 32, 64, 32] : IV) (1 : I) ∧
    tree7 strictRay17 (1 : ℤ) ![48, 0, 32, 0] (Function.update ![64, 32, 64, 32] (1 : I) 16) isoLeaf17_15 ∧
    tree7 strictRay17 (1 : ℤ) (Function.update ![48, 0, 32, 0] (1 : I) 16) ![64, 32, 64, 32] isoLeaf17_14
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 64, 32] : IV) (1 : I) 16 = ![64, 16, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf17_15_ok
  · have eq : Function.update (![48, 0, 32, 0] : IV) (1 : I) 16 = ![48, 16, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf17_14_ok

def isoSub17_2_19 : GridTree := .split 0 48 isoSub17_2_15 isoSub17_2_18
theorem isoSub17_2_19_ok : tree7 strictRay17 (1 : ℤ) ![32, 0, 32, 0] ![64, 32, 64, 32] isoSub17_2_19 := by
  change (![32, 0, 32, 0] : IV) (0 : I) ≤ 48 ∧ 48 ≤ (![64, 32, 64, 32] : IV) (0 : I) ∧
    tree7 strictRay17 (1 : ℤ) ![32, 0, 32, 0] (Function.update ![64, 32, 64, 32] (0 : I) 48) isoSub17_2_15 ∧
    tree7 strictRay17 (1 : ℤ) (Function.update ![32, 0, 32, 0] (0 : I) 48) ![64, 32, 64, 32] isoSub17_2_18
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 64, 32] : IV) (0 : I) 48 = ![48, 32, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub17_2_15_ok
  · have eq : Function.update (![32, 0, 32, 0] : IV) (0 : I) 48 = ![48, 0, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub17_2_18_ok

def isoLeaf17_13 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 0, 0, 1]
theorem isoLeaf17_13_ok : tree7 strictRay17 (1 : ℤ) ![32, 0, 32, 32] ![64, 32, 64, 64] isoLeaf17_13 := by
  change leaf7 strictRay17 (1 : ℤ) ![32, 0, 32, 32] ![64, 32, 64, 64] (some (0 : M)) ![1, 1, 1, 0, 0, 1]
  decide +kernel

def isoSub17_2_21 : GridTree := .split 3 32 isoSub17_2_19 isoLeaf17_13
theorem isoSub17_2_21_ok : tree7 strictRay17 (1 : ℤ) ![32, 0, 32, 0] ![64, 32, 64, 64] isoSub17_2_21 := by
  change (![32, 0, 32, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![64, 32, 64, 64] : IV) (3 : I) ∧
    tree7 strictRay17 (1 : ℤ) ![32, 0, 32, 0] (Function.update ![64, 32, 64, 64] (3 : I) 32) isoSub17_2_19 ∧
    tree7 strictRay17 (1 : ℤ) (Function.update ![32, 0, 32, 0] (3 : I) 32) ![64, 32, 64, 64] isoLeaf17_13
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 64, 64] : IV) (3 : I) 32 = ![64, 32, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub17_2_19_ok
  · have eq : Function.update (![32, 0, 32, 0] : IV) (3 : I) 32 = ![32, 0, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf17_13_ok

def isoSub17_2_22 : GridTree := .split 2 32 isoSub17_2_10 isoSub17_2_21
theorem isoSub17_2_22_ok : tree7 strictRay17 (1 : ℤ) ![32, 0, 0, 0] ![64, 32, 64, 64] isoSub17_2_22 := by
  change (![32, 0, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![64, 32, 64, 64] : IV) (2 : I) ∧
    tree7 strictRay17 (1 : ℤ) ![32, 0, 0, 0] (Function.update ![64, 32, 64, 64] (2 : I) 32) isoSub17_2_10 ∧
    tree7 strictRay17 (1 : ℤ) (Function.update ![32, 0, 0, 0] (2 : I) 32) ![64, 32, 64, 64] isoSub17_2_21
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 64, 64] : IV) (2 : I) 32 = ![64, 32, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub17_2_10_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (2 : I) 32 = ![32, 0, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub17_2_21_ok

end MathProofs.ConcaveCoverage.Box
