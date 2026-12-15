import MathProofs.ThreeWiseEquality.Ray7

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf7_6 : GridTree := .leaf none ![0, 1, 1, 1, 0, 1]
theorem isoLeaf7_6_ok : tree7 strictRay7 (0 : ℤ) ![0, 0, 0, 0] ![32, 64, 64, 64] isoLeaf7_6 := by
  change leaf7 strictRay7 (0 : ℤ) ![0, 0, 0, 0] ![32, 64, 64, 64] none ![0, 1, 1, 1, 0, 1]
  decide +kernel

def isoLeaf7_5 : GridTree := .leaf none ![0, 1, 1, 1, 0, 1]
theorem isoLeaf7_5_ok : tree7 strictRay7 (0 : ℤ) ![32, 0, 0, 0] ![64, 32, 64, 64] isoLeaf7_5 := by
  change leaf7 strictRay7 (0 : ℤ) ![32, 0, 0, 0] ![64, 32, 64, 64] none ![0, 1, 1, 1, 0, 1]
  decide +kernel

def isoLeaf7_4 : GridTree := .leaf none ![0, 1, 1, 1, 0, 1]
theorem isoLeaf7_4_ok : tree7 strictRay7 (0 : ℤ) ![32, 32, 0, 0] ![64, 64, 32, 64] isoLeaf7_4 := by
  change leaf7 strictRay7 (0 : ℤ) ![32, 32, 0, 0] ![64, 64, 32, 64] none ![0, 1, 1, 1, 0, 1]
  decide +kernel

def isoLeaf7_3 : GridTree := .leaf none ![0, 1, 1, 1, 0, 1]
theorem isoLeaf7_3_ok : tree7 strictRay7 (0 : ℤ) ![32, 32, 32, 0] ![48, 64, 64, 32] isoLeaf7_3 := by
  change leaf7 strictRay7 (0 : ℤ) ![32, 32, 32, 0] ![48, 64, 64, 32] none ![0, 1, 1, 1, 0, 1]
  decide +kernel

def isoLeaf7_2 : GridTree := .leaf none ![2, 0, 0, 0, 0, 1]
theorem isoLeaf7_2_ok : tree7 strictRay7 (0 : ℤ) ![48, 32, 32, 0] ![64, 64, 64, 32] isoLeaf7_2 := by
  change leaf7 strictRay7 (0 : ℤ) ![48, 32, 32, 0] ![64, 64, 64, 32] none ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub7_0_5 : GridTree := .split 0 48 isoLeaf7_3 isoLeaf7_2
theorem isoSub7_0_5_ok : tree7 strictRay7 (0 : ℤ) ![32, 32, 32, 0] ![64, 64, 64, 32] isoSub7_0_5 := by
  change (![32, 32, 32, 0] : IV) (0 : I) ≤ 48 ∧ 48 ≤ (![64, 64, 64, 32] : IV) (0 : I) ∧
    tree7 strictRay7 (0 : ℤ) ![32, 32, 32, 0] (Function.update ![64, 64, 64, 32] (0 : I) 48) isoLeaf7_3 ∧
    tree7 strictRay7 (0 : ℤ) (Function.update ![32, 32, 32, 0] (0 : I) 48) ![64, 64, 64, 32] isoLeaf7_2
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 32] : IV) (0 : I) 48 = ![48, 64, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf7_3_ok
  · have eq : Function.update (![32, 32, 32, 0] : IV) (0 : I) 48 = ![48, 32, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf7_2_ok

def isoLeaf7_1 : GridTree := .leaf none ![0, 1, 1, 1, 0, 1]
theorem isoLeaf7_1_ok : tree7 strictRay7 (0 : ℤ) ![32, 32, 32, 32] ![48, 64, 64, 64] isoLeaf7_1 := by
  change leaf7 strictRay7 (0 : ℤ) ![32, 32, 32, 32] ![48, 64, 64, 64] none ![0, 1, 1, 1, 0, 1]
  decide +kernel

def isoLeaf7_0 : GridTree := .leaf none ![2, 0, 0, 0, 0, 1]
theorem isoLeaf7_0_ok : tree7 strictRay7 (0 : ℤ) ![48, 32, 32, 32] ![64, 64, 64, 64] isoLeaf7_0 := by
  change leaf7 strictRay7 (0 : ℤ) ![48, 32, 32, 32] ![64, 64, 64, 64] none ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub7_0_8 : GridTree := .split 0 48 isoLeaf7_1 isoLeaf7_0
theorem isoSub7_0_8_ok : tree7 strictRay7 (0 : ℤ) ![32, 32, 32, 32] ![64, 64, 64, 64] isoSub7_0_8 := by
  change (![32, 32, 32, 32] : IV) (0 : I) ≤ 48 ∧ 48 ≤ (![64, 64, 64, 64] : IV) (0 : I) ∧
    tree7 strictRay7 (0 : ℤ) ![32, 32, 32, 32] (Function.update ![64, 64, 64, 64] (0 : I) 48) isoLeaf7_1 ∧
    tree7 strictRay7 (0 : ℤ) (Function.update ![32, 32, 32, 32] (0 : I) 48) ![64, 64, 64, 64] isoLeaf7_0
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (0 : I) 48 = ![48, 64, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf7_1_ok
  · have eq : Function.update (![32, 32, 32, 32] : IV) (0 : I) 48 = ![48, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf7_0_ok

def isoSub7_0_9 : GridTree := .split 3 32 isoSub7_0_5 isoSub7_0_8
theorem isoSub7_0_9_ok : tree7 strictRay7 (0 : ℤ) ![32, 32, 32, 0] ![64, 64, 64, 64] isoSub7_0_9 := by
  change (![32, 32, 32, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (3 : I) ∧
    tree7 strictRay7 (0 : ℤ) ![32, 32, 32, 0] (Function.update ![64, 64, 64, 64] (3 : I) 32) isoSub7_0_5 ∧
    tree7 strictRay7 (0 : ℤ) (Function.update ![32, 32, 32, 0] (3 : I) 32) ![64, 64, 64, 64] isoSub7_0_8
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (3 : I) 32 = ![64, 64, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub7_0_5_ok
  · have eq : Function.update (![32, 32, 32, 0] : IV) (3 : I) 32 = ![32, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub7_0_8_ok

def isoSub7_0_10 : GridTree := .split 2 32 isoLeaf7_4 isoSub7_0_9
theorem isoSub7_0_10_ok : tree7 strictRay7 (0 : ℤ) ![32, 32, 0, 0] ![64, 64, 64, 64] isoSub7_0_10 := by
  change (![32, 32, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (2 : I) ∧
    tree7 strictRay7 (0 : ℤ) ![32, 32, 0, 0] (Function.update ![64, 64, 64, 64] (2 : I) 32) isoLeaf7_4 ∧
    tree7 strictRay7 (0 : ℤ) (Function.update ![32, 32, 0, 0] (2 : I) 32) ![64, 64, 64, 64] isoSub7_0_9
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (2 : I) 32 = ![64, 64, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf7_4_ok
  · have eq : Function.update (![32, 32, 0, 0] : IV) (2 : I) 32 = ![32, 32, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub7_0_9_ok

def isoSub7_0_11 : GridTree := .split 1 32 isoLeaf7_5 isoSub7_0_10
theorem isoSub7_0_11_ok : tree7 strictRay7 (0 : ℤ) ![32, 0, 0, 0] ![64, 64, 64, 64] isoSub7_0_11 := by
  change (![32, 0, 0, 0] : IV) (1 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (1 : I) ∧
    tree7 strictRay7 (0 : ℤ) ![32, 0, 0, 0] (Function.update ![64, 64, 64, 64] (1 : I) 32) isoLeaf7_5 ∧
    tree7 strictRay7 (0 : ℤ) (Function.update ![32, 0, 0, 0] (1 : I) 32) ![64, 64, 64, 64] isoSub7_0_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (1 : I) 32 = ![64, 32, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf7_5_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (1 : I) 32 = ![32, 32, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub7_0_10_ok

def isoSub7_0_12 : GridTree := .split 0 32 isoLeaf7_6 isoSub7_0_11
theorem isoSub7_0_12_ok : tree7 strictRay7 (0 : ℤ) ![0, 0, 0, 0] ![64, 64, 64, 64] isoSub7_0_12 := by
  change (![0, 0, 0, 0] : IV) (0 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (0 : I) ∧
    tree7 strictRay7 (0 : ℤ) ![0, 0, 0, 0] (Function.update ![64, 64, 64, 64] (0 : I) 32) isoLeaf7_6 ∧
    tree7 strictRay7 (0 : ℤ) (Function.update ![0, 0, 0, 0] (0 : I) 32) ![64, 64, 64, 64] isoSub7_0_11
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (0 : I) 32 = ![32, 64, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf7_6_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (0 : I) 32 = ![32, 0, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub7_0_11_ok

end MathProofs.ConcaveCoverage.Box
