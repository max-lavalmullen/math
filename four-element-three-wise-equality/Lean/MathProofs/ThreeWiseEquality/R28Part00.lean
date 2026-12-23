import MathProofs.ThreeWiseEquality.Ray28

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf28_6 : GridTree := .leaf (some (9 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf28_6_ok : tree7 strictRay28 (1 : ℤ) ![0, 0, 0, 0] ![32, 64, 64, 64] isoLeaf28_6 := by
  change leaf7 strictRay28 (1 : ℤ) ![0, 0, 0, 0] ![32, 64, 64, 64] (some (9 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf28_5 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf28_5_ok : tree7 strictRay28 (1 : ℤ) ![32, 0, 0, 0] ![64, 32, 32, 64] isoLeaf28_5 := by
  change leaf7 strictRay28 (1 : ℤ) ![32, 0, 0, 0] ![64, 32, 32, 64] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf28_4 : GridTree := .leaf (some (0 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf28_4_ok : tree7 strictRay28 (1 : ℤ) ![32, 0, 32, 0] ![64, 32, 64, 32] isoLeaf28_4 := by
  change leaf7 strictRay28 (1 : ℤ) ![32, 0, 32, 0] ![64, 32, 64, 32] (some (0 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf28_3 : GridTree := .leaf (some (0 : M)) ![2, 1, 1, 0, 0, 1]
theorem isoLeaf28_3_ok : tree7 strictRay28 (1 : ℤ) ![32, 0, 32, 32] ![64, 32, 64, 64] isoLeaf28_3 := by
  change leaf7 strictRay28 (1 : ℤ) ![32, 0, 32, 32] ![64, 32, 64, 64] (some (0 : M)) ![2, 1, 1, 0, 0, 1]
  decide +kernel

def isoSub28_0_4 : GridTree := .split 3 32 isoLeaf28_4 isoLeaf28_3
theorem isoSub28_0_4_ok : tree7 strictRay28 (1 : ℤ) ![32, 0, 32, 0] ![64, 32, 64, 64] isoSub28_0_4 := by
  change (![32, 0, 32, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![64, 32, 64, 64] : IV) (3 : I) ∧
    tree7 strictRay28 (1 : ℤ) ![32, 0, 32, 0] (Function.update ![64, 32, 64, 64] (3 : I) 32) isoLeaf28_4 ∧
    tree7 strictRay28 (1 : ℤ) (Function.update ![32, 0, 32, 0] (3 : I) 32) ![64, 32, 64, 64] isoLeaf28_3
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 64, 64] : IV) (3 : I) 32 = ![64, 32, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf28_4_ok
  · have eq : Function.update (![32, 0, 32, 0] : IV) (3 : I) 32 = ![32, 0, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf28_3_ok

def isoSub28_0_5 : GridTree := .split 2 32 isoLeaf28_5 isoSub28_0_4
theorem isoSub28_0_5_ok : tree7 strictRay28 (1 : ℤ) ![32, 0, 0, 0] ![64, 32, 64, 64] isoSub28_0_5 := by
  change (![32, 0, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![64, 32, 64, 64] : IV) (2 : I) ∧
    tree7 strictRay28 (1 : ℤ) ![32, 0, 0, 0] (Function.update ![64, 32, 64, 64] (2 : I) 32) isoLeaf28_5 ∧
    tree7 strictRay28 (1 : ℤ) (Function.update ![32, 0, 0, 0] (2 : I) 32) ![64, 32, 64, 64] isoSub28_0_4
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 64, 64] : IV) (2 : I) 32 = ![64, 32, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf28_5_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (2 : I) 32 = ![32, 0, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub28_0_4_ok

def isoLeaf28_2 : GridTree := .leaf (some (0 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf28_2_ok : tree7 strictRay28 (1 : ℤ) ![32, 32, 0, 0] ![64, 64, 32, 32] isoLeaf28_2 := by
  change leaf7 strictRay28 (1 : ℤ) ![32, 32, 0, 0] ![64, 64, 32, 32] (some (0 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf28_1 : GridTree := .leaf (some (0 : M)) ![2, 1, 0, 1, 0, 1]
theorem isoLeaf28_1_ok : tree7 strictRay28 (1 : ℤ) ![32, 32, 0, 32] ![64, 64, 32, 64] isoLeaf28_1 := by
  change leaf7 strictRay28 (1 : ℤ) ![32, 32, 0, 32] ![64, 64, 32, 64] (some (0 : M)) ![2, 1, 0, 1, 0, 1]
  decide +kernel

def isoSub28_0_8 : GridTree := .split 3 32 isoLeaf28_2 isoLeaf28_1
theorem isoSub28_0_8_ok : tree7 strictRay28 (1 : ℤ) ![32, 32, 0, 0] ![64, 64, 32, 64] isoSub28_0_8 := by
  change (![32, 32, 0, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 32, 64] : IV) (3 : I) ∧
    tree7 strictRay28 (1 : ℤ) ![32, 32, 0, 0] (Function.update ![64, 64, 32, 64] (3 : I) 32) isoLeaf28_2 ∧
    tree7 strictRay28 (1 : ℤ) (Function.update ![32, 32, 0, 0] (3 : I) 32) ![64, 64, 32, 64] isoLeaf28_1
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 32, 64] : IV) (3 : I) 32 = ![64, 64, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf28_2_ok
  · have eq : Function.update (![32, 32, 0, 0] : IV) (3 : I) 32 = ![32, 32, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf28_1_ok

def isoLeaf28_0 : GridTree := .leaf (some (0 : M)) ![2, 1, 0, 0, 1, 1]
theorem isoLeaf28_0_ok : tree7 strictRay28 (1 : ℤ) ![32, 32, 32, 0] ![64, 64, 64, 64] isoLeaf28_0 := by
  change leaf7 strictRay28 (1 : ℤ) ![32, 32, 32, 0] ![64, 64, 64, 64] (some (0 : M)) ![2, 1, 0, 0, 1, 1]
  decide +kernel

def isoSub28_0_10 : GridTree := .split 2 32 isoSub28_0_8 isoLeaf28_0
theorem isoSub28_0_10_ok : tree7 strictRay28 (1 : ℤ) ![32, 32, 0, 0] ![64, 64, 64, 64] isoSub28_0_10 := by
  change (![32, 32, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (2 : I) ∧
    tree7 strictRay28 (1 : ℤ) ![32, 32, 0, 0] (Function.update ![64, 64, 64, 64] (2 : I) 32) isoSub28_0_8 ∧
    tree7 strictRay28 (1 : ℤ) (Function.update ![32, 32, 0, 0] (2 : I) 32) ![64, 64, 64, 64] isoLeaf28_0
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (2 : I) 32 = ![64, 64, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub28_0_8_ok
  · have eq : Function.update (![32, 32, 0, 0] : IV) (2 : I) 32 = ![32, 32, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf28_0_ok

def isoSub28_0_11 : GridTree := .split 1 32 isoSub28_0_5 isoSub28_0_10
theorem isoSub28_0_11_ok : tree7 strictRay28 (1 : ℤ) ![32, 0, 0, 0] ![64, 64, 64, 64] isoSub28_0_11 := by
  change (![32, 0, 0, 0] : IV) (1 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (1 : I) ∧
    tree7 strictRay28 (1 : ℤ) ![32, 0, 0, 0] (Function.update ![64, 64, 64, 64] (1 : I) 32) isoSub28_0_5 ∧
    tree7 strictRay28 (1 : ℤ) (Function.update ![32, 0, 0, 0] (1 : I) 32) ![64, 64, 64, 64] isoSub28_0_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (1 : I) 32 = ![64, 32, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub28_0_5_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (1 : I) 32 = ![32, 32, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub28_0_10_ok

def isoSub28_0_12 : GridTree := .split 0 32 isoLeaf28_6 isoSub28_0_11
theorem isoSub28_0_12_ok : tree7 strictRay28 (1 : ℤ) ![0, 0, 0, 0] ![64, 64, 64, 64] isoSub28_0_12 := by
  change (![0, 0, 0, 0] : IV) (0 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (0 : I) ∧
    tree7 strictRay28 (1 : ℤ) ![0, 0, 0, 0] (Function.update ![64, 64, 64, 64] (0 : I) 32) isoLeaf28_6 ∧
    tree7 strictRay28 (1 : ℤ) (Function.update ![0, 0, 0, 0] (0 : I) 32) ![64, 64, 64, 64] isoSub28_0_11
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (0 : I) 32 = ![32, 64, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf28_6_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (0 : I) 32 = ![32, 0, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub28_0_11_ok

end MathProofs.ConcaveCoverage.Box
