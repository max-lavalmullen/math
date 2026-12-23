import MathProofs.ThreeWiseEquality.Ray25

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf25_12 : GridTree := .leaf (some (3 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf25_12_ok : tree7 strictRay25 (2 : ℤ) ![32, 32, 0, 0] ![48, 64, 32, 32] isoLeaf25_12 := by
  change leaf7 strictRay25 (2 : ℤ) ![32, 32, 0, 0] ![48, 64, 32, 32] (some (3 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf25_11 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf25_11_ok : tree7 strictRay25 (2 : ℤ) ![48, 32, 0, 0] ![64, 48, 32, 32] isoLeaf25_11 := by
  change leaf7 strictRay25 (2 : ℤ) ![48, 32, 0, 0] ![64, 48, 32, 32] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf25_10 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf25_10_ok : tree7 strictRay25 (2 : ℤ) ![48, 48, 0, 0] ![64, 64, 32, 32] isoLeaf25_10 := by
  change leaf7 strictRay25 (2 : ℤ) ![48, 48, 0, 0] ![64, 64, 32, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub25_3_3 : GridTree := .split 1 48 isoLeaf25_11 isoLeaf25_10
theorem isoSub25_3_3_ok : tree7 strictRay25 (2 : ℤ) ![48, 32, 0, 0] ![64, 64, 32, 32] isoSub25_3_3 := by
  change (![48, 32, 0, 0] : IV) (1 : I) ≤ 48 ∧ 48 ≤ (![64, 64, 32, 32] : IV) (1 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![48, 32, 0, 0] (Function.update ![64, 64, 32, 32] (1 : I) 48) isoLeaf25_11 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![48, 32, 0, 0] (1 : I) 48) ![64, 64, 32, 32] isoLeaf25_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 32, 32] : IV) (1 : I) 48 = ![64, 48, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_11_ok
  · have eq : Function.update (![48, 32, 0, 0] : IV) (1 : I) 48 = ![48, 48, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_10_ok

def isoSub25_3_4 : GridTree := .split 0 48 isoLeaf25_12 isoSub25_3_3
theorem isoSub25_3_4_ok : tree7 strictRay25 (2 : ℤ) ![32, 32, 0, 0] ![64, 64, 32, 32] isoSub25_3_4 := by
  change (![32, 32, 0, 0] : IV) (0 : I) ≤ 48 ∧ 48 ≤ (![64, 64, 32, 32] : IV) (0 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![32, 32, 0, 0] (Function.update ![64, 64, 32, 32] (0 : I) 48) isoLeaf25_12 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![32, 32, 0, 0] (0 : I) 48) ![64, 64, 32, 32] isoSub25_3_3
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 32, 32] : IV) (0 : I) 48 = ![48, 64, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_12_ok
  · have eq : Function.update (![32, 32, 0, 0] : IV) (0 : I) 48 = ![48, 32, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_3_3_ok

def isoLeaf25_9 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf25_9_ok : tree7 strictRay25 (2 : ℤ) ![32, 32, 0, 32] ![48, 48, 16, 64] isoLeaf25_9 := by
  change leaf7 strictRay25 (2 : ℤ) ![32, 32, 0, 32] ![48, 48, 16, 64] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf25_8 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf25_8_ok : tree7 strictRay25 (2 : ℤ) ![32, 32, 16, 32] ![48, 48, 32, 64] isoLeaf25_8 := by
  change leaf7 strictRay25 (2 : ℤ) ![32, 32, 16, 32] ![48, 48, 32, 64] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub25_3_7 : GridTree := .split 2 16 isoLeaf25_9 isoLeaf25_8
theorem isoSub25_3_7_ok : tree7 strictRay25 (2 : ℤ) ![32, 32, 0, 32] ![48, 48, 32, 64] isoSub25_3_7 := by
  change (![32, 32, 0, 32] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![48, 48, 32, 64] : IV) (2 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![32, 32, 0, 32] (Function.update ![48, 48, 32, 64] (2 : I) 16) isoLeaf25_9 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![32, 32, 0, 32] (2 : I) 16) ![48, 48, 32, 64] isoLeaf25_8
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 48, 32, 64] : IV) (2 : I) 16 = ![48, 48, 16, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_9_ok
  · have eq : Function.update (![32, 32, 0, 32] : IV) (2 : I) 16 = ![32, 32, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_8_ok

def isoLeaf25_7 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf25_7_ok : tree7 strictRay25 (2 : ℤ) ![32, 48, 0, 32] ![48, 64, 32, 64] isoLeaf25_7 := by
  change leaf7 strictRay25 (2 : ℤ) ![32, 48, 0, 32] ![48, 64, 32, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub25_3_9 : GridTree := .split 1 48 isoSub25_3_7 isoLeaf25_7
theorem isoSub25_3_9_ok : tree7 strictRay25 (2 : ℤ) ![32, 32, 0, 32] ![48, 64, 32, 64] isoSub25_3_9 := by
  change (![32, 32, 0, 32] : IV) (1 : I) ≤ 48 ∧ 48 ≤ (![48, 64, 32, 64] : IV) (1 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![32, 32, 0, 32] (Function.update ![48, 64, 32, 64] (1 : I) 48) isoSub25_3_7 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![32, 32, 0, 32] (1 : I) 48) ![48, 64, 32, 64] isoLeaf25_7
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 64, 32, 64] : IV) (1 : I) 48 = ![48, 48, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_3_7_ok
  · have eq : Function.update (![32, 32, 0, 32] : IV) (1 : I) 48 = ![32, 48, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_7_ok

def isoLeaf25_6 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf25_6_ok : tree7 strictRay25 (2 : ℤ) ![48, 32, 0, 32] ![64, 64, 32, 64] isoLeaf25_6 := by
  change leaf7 strictRay25 (2 : ℤ) ![48, 32, 0, 32] ![64, 64, 32, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub25_3_11 : GridTree := .split 0 48 isoSub25_3_9 isoLeaf25_6
theorem isoSub25_3_11_ok : tree7 strictRay25 (2 : ℤ) ![32, 32, 0, 32] ![64, 64, 32, 64] isoSub25_3_11 := by
  change (![32, 32, 0, 32] : IV) (0 : I) ≤ 48 ∧ 48 ≤ (![64, 64, 32, 64] : IV) (0 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![32, 32, 0, 32] (Function.update ![64, 64, 32, 64] (0 : I) 48) isoSub25_3_9 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![32, 32, 0, 32] (0 : I) 48) ![64, 64, 32, 64] isoLeaf25_6
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 32, 64] : IV) (0 : I) 48 = ![48, 64, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_3_9_ok
  · have eq : Function.update (![32, 32, 0, 32] : IV) (0 : I) 48 = ![48, 32, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_6_ok

def isoSub25_3_12 : GridTree := .split 3 32 isoSub25_3_4 isoSub25_3_11
theorem isoSub25_3_12_ok : tree7 strictRay25 (2 : ℤ) ![32, 32, 0, 0] ![64, 64, 32, 64] isoSub25_3_12 := by
  change (![32, 32, 0, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 32, 64] : IV) (3 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![32, 32, 0, 0] (Function.update ![64, 64, 32, 64] (3 : I) 32) isoSub25_3_4 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![32, 32, 0, 0] (3 : I) 32) ![64, 64, 32, 64] isoSub25_3_11
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 32, 64] : IV) (3 : I) 32 = ![64, 64, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_3_4_ok
  · have eq : Function.update (![32, 32, 0, 0] : IV) (3 : I) 32 = ![32, 32, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_3_11_ok

def isoLeaf25_5 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf25_5_ok : tree7 strictRay25 (2 : ℤ) ![32, 32, 32, 0] ![48, 48, 48, 16] isoLeaf25_5 := by
  change leaf7 strictRay25 (2 : ℤ) ![32, 32, 32, 0] ![48, 48, 48, 16] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf25_4 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf25_4_ok : tree7 strictRay25 (2 : ℤ) ![32, 32, 32, 16] ![48, 48, 48, 32] isoLeaf25_4 := by
  change leaf7 strictRay25 (2 : ℤ) ![32, 32, 32, 16] ![48, 48, 48, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub25_3_15 : GridTree := .split 3 16 isoLeaf25_5 isoLeaf25_4
theorem isoSub25_3_15_ok : tree7 strictRay25 (2 : ℤ) ![32, 32, 32, 0] ![48, 48, 48, 32] isoSub25_3_15 := by
  change (![32, 32, 32, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![48, 48, 48, 32] : IV) (3 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![32, 32, 32, 0] (Function.update ![48, 48, 48, 32] (3 : I) 16) isoLeaf25_5 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![32, 32, 32, 0] (3 : I) 16) ![48, 48, 48, 32] isoLeaf25_4
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 48, 48, 32] : IV) (3 : I) 16 = ![48, 48, 48, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_5_ok
  · have eq : Function.update (![32, 32, 32, 0] : IV) (3 : I) 16 = ![32, 32, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_4_ok

def isoLeaf25_3 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf25_3_ok : tree7 strictRay25 (2 : ℤ) ![32, 32, 48, 0] ![48, 48, 64, 32] isoLeaf25_3 := by
  change leaf7 strictRay25 (2 : ℤ) ![32, 32, 48, 0] ![48, 48, 64, 32] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub25_3_17 : GridTree := .split 2 48 isoSub25_3_15 isoLeaf25_3
theorem isoSub25_3_17_ok : tree7 strictRay25 (2 : ℤ) ![32, 32, 32, 0] ![48, 48, 64, 32] isoSub25_3_17 := by
  change (![32, 32, 32, 0] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![48, 48, 64, 32] : IV) (2 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![32, 32, 32, 0] (Function.update ![48, 48, 64, 32] (2 : I) 48) isoSub25_3_15 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![32, 32, 32, 0] (2 : I) 48) ![48, 48, 64, 32] isoLeaf25_3
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 48, 64, 32] : IV) (2 : I) 48 = ![48, 48, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_3_15_ok
  · have eq : Function.update (![32, 32, 32, 0] : IV) (2 : I) 48 = ![32, 32, 48, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_3_ok

def isoLeaf25_2 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf25_2_ok : tree7 strictRay25 (2 : ℤ) ![32, 48, 32, 0] ![48, 64, 64, 32] isoLeaf25_2 := by
  change leaf7 strictRay25 (2 : ℤ) ![32, 48, 32, 0] ![48, 64, 64, 32] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub25_3_19 : GridTree := .split 1 48 isoSub25_3_17 isoLeaf25_2
theorem isoSub25_3_19_ok : tree7 strictRay25 (2 : ℤ) ![32, 32, 32, 0] ![48, 64, 64, 32] isoSub25_3_19 := by
  change (![32, 32, 32, 0] : IV) (1 : I) ≤ 48 ∧ 48 ≤ (![48, 64, 64, 32] : IV) (1 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![32, 32, 32, 0] (Function.update ![48, 64, 64, 32] (1 : I) 48) isoSub25_3_17 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![32, 32, 32, 0] (1 : I) 48) ![48, 64, 64, 32] isoLeaf25_2
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 64, 64, 32] : IV) (1 : I) 48 = ![48, 48, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_3_17_ok
  · have eq : Function.update (![32, 32, 32, 0] : IV) (1 : I) 48 = ![32, 48, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_2_ok

def isoLeaf25_1 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf25_1_ok : tree7 strictRay25 (2 : ℤ) ![48, 32, 32, 0] ![64, 64, 64, 32] isoLeaf25_1 := by
  change leaf7 strictRay25 (2 : ℤ) ![48, 32, 32, 0] ![64, 64, 64, 32] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub25_3_21 : GridTree := .split 0 48 isoSub25_3_19 isoLeaf25_1
theorem isoSub25_3_21_ok : tree7 strictRay25 (2 : ℤ) ![32, 32, 32, 0] ![64, 64, 64, 32] isoSub25_3_21 := by
  change (![32, 32, 32, 0] : IV) (0 : I) ≤ 48 ∧ 48 ≤ (![64, 64, 64, 32] : IV) (0 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![32, 32, 32, 0] (Function.update ![64, 64, 64, 32] (0 : I) 48) isoSub25_3_19 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![32, 32, 32, 0] (0 : I) 48) ![64, 64, 64, 32] isoLeaf25_1
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 32] : IV) (0 : I) 48 = ![48, 64, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_3_19_ok
  · have eq : Function.update (![32, 32, 32, 0] : IV) (0 : I) 48 = ![48, 32, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_1_ok

def isoLeaf25_0 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf25_0_ok : tree7 strictRay25 (2 : ℤ) ![32, 32, 32, 32] ![64, 64, 64, 64] isoLeaf25_0 := by
  change leaf7 strictRay25 (2 : ℤ) ![32, 32, 32, 32] ![64, 64, 64, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub25_3_23 : GridTree := .split 3 32 isoSub25_3_21 isoLeaf25_0
theorem isoSub25_3_23_ok : tree7 strictRay25 (2 : ℤ) ![32, 32, 32, 0] ![64, 64, 64, 64] isoSub25_3_23 := by
  change (![32, 32, 32, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (3 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![32, 32, 32, 0] (Function.update ![64, 64, 64, 64] (3 : I) 32) isoSub25_3_21 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![32, 32, 32, 0] (3 : I) 32) ![64, 64, 64, 64] isoLeaf25_0
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (3 : I) 32 = ![64, 64, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_3_21_ok
  · have eq : Function.update (![32, 32, 32, 0] : IV) (3 : I) 32 = ![32, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_0_ok

def isoSub25_3_24 : GridTree := .split 2 32 isoSub25_3_12 isoSub25_3_23
theorem isoSub25_3_24_ok : tree7 strictRay25 (2 : ℤ) ![32, 32, 0, 0] ![64, 64, 64, 64] isoSub25_3_24 := by
  change (![32, 32, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (2 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![32, 32, 0, 0] (Function.update ![64, 64, 64, 64] (2 : I) 32) isoSub25_3_12 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![32, 32, 0, 0] (2 : I) 32) ![64, 64, 64, 64] isoSub25_3_23
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (2 : I) 32 = ![64, 64, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_3_12_ok
  · have eq : Function.update (![32, 32, 0, 0] : IV) (2 : I) 32 = ![32, 32, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_3_23_ok

end MathProofs.ConcaveCoverage.Box
