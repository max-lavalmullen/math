import MathProofs.ThreeWiseEquality.Ray25

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf25_23 : GridTree := .leaf (some (3 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf25_23_ok : tree7 strictRay25 (2 : ℤ) ![32, 0, 0, 0] ![64, 32, 32, 32] isoLeaf25_23 := by
  change leaf7 strictRay25 (2 : ℤ) ![32, 0, 0, 0] ![64, 32, 32, 32] (some (3 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf25_22 : GridTree := .leaf (some (6 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf25_22_ok : tree7 strictRay25 (2 : ℤ) ![32, 0, 0, 32] ![48, 32, 32, 64] isoLeaf25_22 := by
  change leaf7 strictRay25 (2 : ℤ) ![32, 0, 0, 32] ![48, 32, 32, 64] (some (6 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf25_21 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf25_21_ok : tree7 strictRay25 (2 : ℤ) ![48, 0, 0, 32] ![64, 16, 32, 64] isoLeaf25_21 := by
  change leaf7 strictRay25 (2 : ℤ) ![48, 0, 0, 32] ![64, 16, 32, 64] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf25_20 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf25_20_ok : tree7 strictRay25 (2 : ℤ) ![48, 16, 0, 32] ![64, 32, 32, 64] isoLeaf25_20 := by
  change leaf7 strictRay25 (2 : ℤ) ![48, 16, 0, 32] ![64, 32, 32, 64] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub25_2_4 : GridTree := .split 1 16 isoLeaf25_21 isoLeaf25_20
theorem isoSub25_2_4_ok : tree7 strictRay25 (2 : ℤ) ![48, 0, 0, 32] ![64, 32, 32, 64] isoSub25_2_4 := by
  change (![48, 0, 0, 32] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![64, 32, 32, 64] : IV) (1 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![48, 0, 0, 32] (Function.update ![64, 32, 32, 64] (1 : I) 16) isoLeaf25_21 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![48, 0, 0, 32] (1 : I) 16) ![64, 32, 32, 64] isoLeaf25_20
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 32, 64] : IV) (1 : I) 16 = ![64, 16, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_21_ok
  · have eq : Function.update (![48, 0, 0, 32] : IV) (1 : I) 16 = ![48, 16, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_20_ok

def isoSub25_2_5 : GridTree := .split 0 48 isoLeaf25_22 isoSub25_2_4
theorem isoSub25_2_5_ok : tree7 strictRay25 (2 : ℤ) ![32, 0, 0, 32] ![64, 32, 32, 64] isoSub25_2_5 := by
  change (![32, 0, 0, 32] : IV) (0 : I) ≤ 48 ∧ 48 ≤ (![64, 32, 32, 64] : IV) (0 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![32, 0, 0, 32] (Function.update ![64, 32, 32, 64] (0 : I) 48) isoLeaf25_22 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![32, 0, 0, 32] (0 : I) 48) ![64, 32, 32, 64] isoSub25_2_4
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 32, 64] : IV) (0 : I) 48 = ![48, 32, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_22_ok
  · have eq : Function.update (![32, 0, 0, 32] : IV) (0 : I) 48 = ![48, 0, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_2_4_ok

def isoSub25_2_6 : GridTree := .split 3 32 isoLeaf25_23 isoSub25_2_5
theorem isoSub25_2_6_ok : tree7 strictRay25 (2 : ℤ) ![32, 0, 0, 0] ![64, 32, 32, 64] isoSub25_2_6 := by
  change (![32, 0, 0, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![64, 32, 32, 64] : IV) (3 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![32, 0, 0, 0] (Function.update ![64, 32, 32, 64] (3 : I) 32) isoLeaf25_23 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![32, 0, 0, 0] (3 : I) 32) ![64, 32, 32, 64] isoSub25_2_5
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 32, 64] : IV) (3 : I) 32 = ![64, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_23_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (3 : I) 32 = ![32, 0, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_2_5_ok

def isoLeaf25_19 : GridTree := .leaf (some (5 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf25_19_ok : tree7 strictRay25 (2 : ℤ) ![32, 0, 32, 0] ![48, 32, 64, 32] isoLeaf25_19 := by
  change leaf7 strictRay25 (2 : ℤ) ![32, 0, 32, 0] ![48, 32, 64, 32] (some (5 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf25_18 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf25_18_ok : tree7 strictRay25 (2 : ℤ) ![48, 0, 32, 0] ![64, 16, 64, 32] isoLeaf25_18 := by
  change leaf7 strictRay25 (2 : ℤ) ![48, 0, 32, 0] ![64, 16, 64, 32] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf25_17 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf25_17_ok : tree7 strictRay25 (2 : ℤ) ![48, 16, 32, 0] ![64, 32, 64, 32] isoLeaf25_17 := by
  change leaf7 strictRay25 (2 : ℤ) ![48, 16, 32, 0] ![64, 32, 64, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub25_2_10 : GridTree := .split 1 16 isoLeaf25_18 isoLeaf25_17
theorem isoSub25_2_10_ok : tree7 strictRay25 (2 : ℤ) ![48, 0, 32, 0] ![64, 32, 64, 32] isoSub25_2_10 := by
  change (![48, 0, 32, 0] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![64, 32, 64, 32] : IV) (1 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![48, 0, 32, 0] (Function.update ![64, 32, 64, 32] (1 : I) 16) isoLeaf25_18 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![48, 0, 32, 0] (1 : I) 16) ![64, 32, 64, 32] isoLeaf25_17
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 64, 32] : IV) (1 : I) 16 = ![64, 16, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_18_ok
  · have eq : Function.update (![48, 0, 32, 0] : IV) (1 : I) 16 = ![48, 16, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_17_ok

def isoSub25_2_11 : GridTree := .split 0 48 isoLeaf25_19 isoSub25_2_10
theorem isoSub25_2_11_ok : tree7 strictRay25 (2 : ℤ) ![32, 0, 32, 0] ![64, 32, 64, 32] isoSub25_2_11 := by
  change (![32, 0, 32, 0] : IV) (0 : I) ≤ 48 ∧ 48 ≤ (![64, 32, 64, 32] : IV) (0 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![32, 0, 32, 0] (Function.update ![64, 32, 64, 32] (0 : I) 48) isoLeaf25_19 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![32, 0, 32, 0] (0 : I) 48) ![64, 32, 64, 32] isoSub25_2_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 64, 32] : IV) (0 : I) 48 = ![48, 32, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_19_ok
  · have eq : Function.update (![32, 0, 32, 0] : IV) (0 : I) 48 = ![48, 0, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_2_10_ok

def isoLeaf25_16 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf25_16_ok : tree7 strictRay25 (2 : ℤ) ![32, 0, 32, 32] ![48, 16, 48, 64] isoLeaf25_16 := by
  change leaf7 strictRay25 (2 : ℤ) ![32, 0, 32, 32] ![48, 16, 48, 64] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf25_15 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf25_15_ok : tree7 strictRay25 (2 : ℤ) ![32, 0, 48, 32] ![48, 16, 64, 64] isoLeaf25_15 := by
  change leaf7 strictRay25 (2 : ℤ) ![32, 0, 48, 32] ![48, 16, 64, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub25_2_14 : GridTree := .split 2 48 isoLeaf25_16 isoLeaf25_15
theorem isoSub25_2_14_ok : tree7 strictRay25 (2 : ℤ) ![32, 0, 32, 32] ![48, 16, 64, 64] isoSub25_2_14 := by
  change (![32, 0, 32, 32] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![48, 16, 64, 64] : IV) (2 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![32, 0, 32, 32] (Function.update ![48, 16, 64, 64] (2 : I) 48) isoLeaf25_16 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![32, 0, 32, 32] (2 : I) 48) ![48, 16, 64, 64] isoLeaf25_15
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 16, 64, 64] : IV) (2 : I) 48 = ![48, 16, 48, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_16_ok
  · have eq : Function.update (![32, 0, 32, 32] : IV) (2 : I) 48 = ![32, 0, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_15_ok

def isoLeaf25_14 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf25_14_ok : tree7 strictRay25 (2 : ℤ) ![32, 16, 32, 32] ![48, 32, 64, 64] isoLeaf25_14 := by
  change leaf7 strictRay25 (2 : ℤ) ![32, 16, 32, 32] ![48, 32, 64, 64] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub25_2_16 : GridTree := .split 1 16 isoSub25_2_14 isoLeaf25_14
theorem isoSub25_2_16_ok : tree7 strictRay25 (2 : ℤ) ![32, 0, 32, 32] ![48, 32, 64, 64] isoSub25_2_16 := by
  change (![32, 0, 32, 32] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![48, 32, 64, 64] : IV) (1 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![32, 0, 32, 32] (Function.update ![48, 32, 64, 64] (1 : I) 16) isoSub25_2_14 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![32, 0, 32, 32] (1 : I) 16) ![48, 32, 64, 64] isoLeaf25_14
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 32, 64, 64] : IV) (1 : I) 16 = ![48, 16, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_2_14_ok
  · have eq : Function.update (![32, 0, 32, 32] : IV) (1 : I) 16 = ![32, 16, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_14_ok

def isoLeaf25_13 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf25_13_ok : tree7 strictRay25 (2 : ℤ) ![48, 0, 32, 32] ![64, 32, 64, 64] isoLeaf25_13 := by
  change leaf7 strictRay25 (2 : ℤ) ![48, 0, 32, 32] ![64, 32, 64, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub25_2_18 : GridTree := .split 0 48 isoSub25_2_16 isoLeaf25_13
theorem isoSub25_2_18_ok : tree7 strictRay25 (2 : ℤ) ![32, 0, 32, 32] ![64, 32, 64, 64] isoSub25_2_18 := by
  change (![32, 0, 32, 32] : IV) (0 : I) ≤ 48 ∧ 48 ≤ (![64, 32, 64, 64] : IV) (0 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![32, 0, 32, 32] (Function.update ![64, 32, 64, 64] (0 : I) 48) isoSub25_2_16 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![32, 0, 32, 32] (0 : I) 48) ![64, 32, 64, 64] isoLeaf25_13
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 64, 64] : IV) (0 : I) 48 = ![48, 32, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_2_16_ok
  · have eq : Function.update (![32, 0, 32, 32] : IV) (0 : I) 48 = ![48, 0, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_13_ok

def isoSub25_2_19 : GridTree := .split 3 32 isoSub25_2_11 isoSub25_2_18
theorem isoSub25_2_19_ok : tree7 strictRay25 (2 : ℤ) ![32, 0, 32, 0] ![64, 32, 64, 64] isoSub25_2_19 := by
  change (![32, 0, 32, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![64, 32, 64, 64] : IV) (3 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![32, 0, 32, 0] (Function.update ![64, 32, 64, 64] (3 : I) 32) isoSub25_2_11 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![32, 0, 32, 0] (3 : I) 32) ![64, 32, 64, 64] isoSub25_2_18
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 64, 64] : IV) (3 : I) 32 = ![64, 32, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_2_11_ok
  · have eq : Function.update (![32, 0, 32, 0] : IV) (3 : I) 32 = ![32, 0, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_2_18_ok

def isoSub25_2_20 : GridTree := .split 2 32 isoSub25_2_6 isoSub25_2_19
theorem isoSub25_2_20_ok : tree7 strictRay25 (2 : ℤ) ![32, 0, 0, 0] ![64, 32, 64, 64] isoSub25_2_20 := by
  change (![32, 0, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![64, 32, 64, 64] : IV) (2 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![32, 0, 0, 0] (Function.update ![64, 32, 64, 64] (2 : I) 32) isoSub25_2_6 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![32, 0, 0, 0] (2 : I) 32) ![64, 32, 64, 64] isoSub25_2_19
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 64, 64] : IV) (2 : I) 32 = ![64, 32, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_2_6_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (2 : I) 32 = ![32, 0, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_2_19_ok

end MathProofs.ConcaveCoverage.Box
