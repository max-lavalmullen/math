import MathProofs.ThreeWiseEquality.Ray35

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf35_13 : GridTree := .leaf none ![0, 2, 2, 2, 2, 1]
theorem isoLeaf35_13_ok : tree7 strictRay35 (-1 : ℤ) ![0, 0, 0, 0] ![32, 32, 32, 32] isoLeaf35_13 := by
  change leaf7 strictRay35 (-1 : ℤ) ![0, 0, 0, 0] ![32, 32, 32, 32] none ![0, 2, 2, 2, 2, 1]
  decide +kernel

def isoLeaf35_12 : GridTree := .leaf none ![0, 2, 2, 2, 2, 1]
theorem isoLeaf35_12_ok : tree7 strictRay35 (-1 : ℤ) ![0, 0, 0, 32] ![16, 32, 32, 64] isoLeaf35_12 := by
  change leaf7 strictRay35 (-1 : ℤ) ![0, 0, 0, 32] ![16, 32, 32, 64] none ![0, 2, 2, 2, 2, 1]
  decide +kernel

def isoLeaf35_11 : GridTree := .leaf none ![1, 1, 2, 1, 1, 1]
theorem isoLeaf35_11_ok : tree7 strictRay35 (-1 : ℤ) ![16, 0, 0, 32] ![32, 32, 32, 64] isoLeaf35_11 := by
  change leaf7 strictRay35 (-1 : ℤ) ![16, 0, 0, 32] ![32, 32, 32, 64] none ![1, 1, 2, 1, 1, 1]
  decide +kernel

def isoSub35_0_3 : GridTree := .split 0 16 isoLeaf35_12 isoLeaf35_11
theorem isoSub35_0_3_ok : tree7 strictRay35 (-1 : ℤ) ![0, 0, 0, 32] ![32, 32, 32, 64] isoSub35_0_3 := by
  change (![0, 0, 0, 32] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 32, 64] : IV) (0 : I) ∧
    tree7 strictRay35 (-1 : ℤ) ![0, 0, 0, 32] (Function.update ![32, 32, 32, 64] (0 : I) 16) isoLeaf35_12 ∧
    tree7 strictRay35 (-1 : ℤ) (Function.update ![0, 0, 0, 32] (0 : I) 16) ![32, 32, 32, 64] isoLeaf35_11
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 64] : IV) (0 : I) 16 = ![16, 32, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf35_12_ok
  · have eq : Function.update (![0, 0, 0, 32] : IV) (0 : I) 16 = ![16, 0, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf35_11_ok

def isoSub35_0_4 : GridTree := .split 3 32 isoLeaf35_13 isoSub35_0_3
theorem isoSub35_0_4_ok : tree7 strictRay35 (-1 : ℤ) ![0, 0, 0, 0] ![32, 32, 32, 64] isoSub35_0_4 := by
  change (![0, 0, 0, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![32, 32, 32, 64] : IV) (3 : I) ∧
    tree7 strictRay35 (-1 : ℤ) ![0, 0, 0, 0] (Function.update ![32, 32, 32, 64] (3 : I) 32) isoLeaf35_13 ∧
    tree7 strictRay35 (-1 : ℤ) (Function.update ![0, 0, 0, 0] (3 : I) 32) ![32, 32, 32, 64] isoSub35_0_3
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 64] : IV) (3 : I) 32 = ![32, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf35_13_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (3 : I) 32 = ![0, 0, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub35_0_3_ok

def isoLeaf35_10 : GridTree := .leaf none ![0, 2, 2, 2, 2, 1]
theorem isoLeaf35_10_ok : tree7 strictRay35 (-1 : ℤ) ![0, 0, 32, 0] ![16, 32, 64, 32] isoLeaf35_10 := by
  change leaf7 strictRay35 (-1 : ℤ) ![0, 0, 32, 0] ![16, 32, 64, 32] none ![0, 2, 2, 2, 2, 1]
  decide +kernel

def isoLeaf35_9 : GridTree := .leaf none ![1, 1, 2, 1, 1, 1]
theorem isoLeaf35_9_ok : tree7 strictRay35 (-1 : ℤ) ![16, 0, 32, 0] ![32, 32, 64, 32] isoLeaf35_9 := by
  change leaf7 strictRay35 (-1 : ℤ) ![16, 0, 32, 0] ![32, 32, 64, 32] none ![1, 1, 2, 1, 1, 1]
  decide +kernel

def isoSub35_0_7 : GridTree := .split 0 16 isoLeaf35_10 isoLeaf35_9
theorem isoSub35_0_7_ok : tree7 strictRay35 (-1 : ℤ) ![0, 0, 32, 0] ![32, 32, 64, 32] isoSub35_0_7 := by
  change (![0, 0, 32, 0] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 64, 32] : IV) (0 : I) ∧
    tree7 strictRay35 (-1 : ℤ) ![0, 0, 32, 0] (Function.update ![32, 32, 64, 32] (0 : I) 16) isoLeaf35_10 ∧
    tree7 strictRay35 (-1 : ℤ) (Function.update ![0, 0, 32, 0] (0 : I) 16) ![32, 32, 64, 32] isoLeaf35_9
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 32] : IV) (0 : I) 16 = ![16, 32, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf35_10_ok
  · have eq : Function.update (![0, 0, 32, 0] : IV) (0 : I) 16 = ![16, 0, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf35_9_ok

def isoLeaf35_8 : GridTree := .leaf none ![1, 1, 2, 1, 1, 1]
theorem isoLeaf35_8_ok : tree7 strictRay35 (-1 : ℤ) ![0, 0, 32, 32] ![32, 32, 64, 64] isoLeaf35_8 := by
  change leaf7 strictRay35 (-1 : ℤ) ![0, 0, 32, 32] ![32, 32, 64, 64] none ![1, 1, 2, 1, 1, 1]
  decide +kernel

def isoSub35_0_9 : GridTree := .split 3 32 isoSub35_0_7 isoLeaf35_8
theorem isoSub35_0_9_ok : tree7 strictRay35 (-1 : ℤ) ![0, 0, 32, 0] ![32, 32, 64, 64] isoSub35_0_9 := by
  change (![0, 0, 32, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![32, 32, 64, 64] : IV) (3 : I) ∧
    tree7 strictRay35 (-1 : ℤ) ![0, 0, 32, 0] (Function.update ![32, 32, 64, 64] (3 : I) 32) isoSub35_0_7 ∧
    tree7 strictRay35 (-1 : ℤ) (Function.update ![0, 0, 32, 0] (3 : I) 32) ![32, 32, 64, 64] isoLeaf35_8
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 64] : IV) (3 : I) 32 = ![32, 32, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub35_0_7_ok
  · have eq : Function.update (![0, 0, 32, 0] : IV) (3 : I) 32 = ![0, 0, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf35_8_ok

def isoSub35_0_10 : GridTree := .split 2 32 isoSub35_0_4 isoSub35_0_9
theorem isoSub35_0_10_ok : tree7 strictRay35 (-1 : ℤ) ![0, 0, 0, 0] ![32, 32, 64, 64] isoSub35_0_10 := by
  change (![0, 0, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![32, 32, 64, 64] : IV) (2 : I) ∧
    tree7 strictRay35 (-1 : ℤ) ![0, 0, 0, 0] (Function.update ![32, 32, 64, 64] (2 : I) 32) isoSub35_0_4 ∧
    tree7 strictRay35 (-1 : ℤ) (Function.update ![0, 0, 0, 0] (2 : I) 32) ![32, 32, 64, 64] isoSub35_0_9
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 64] : IV) (2 : I) 32 = ![32, 32, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub35_0_4_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (2 : I) 32 = ![0, 0, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub35_0_9_ok

def isoLeaf35_7 : GridTree := .leaf none ![0, 2, 2, 2, 2, 1]
theorem isoLeaf35_7_ok : tree7 strictRay35 (-1 : ℤ) ![0, 32, 0, 0] ![32, 64, 32, 32] isoLeaf35_7 := by
  change leaf7 strictRay35 (-1 : ℤ) ![0, 32, 0, 0] ![32, 64, 32, 32] none ![0, 2, 2, 2, 2, 1]
  decide +kernel

def isoLeaf35_6 : GridTree := .leaf none ![1, 1, 2, 1, 1, 1]
theorem isoLeaf35_6_ok : tree7 strictRay35 (-1 : ℤ) ![0, 32, 0, 32] ![32, 64, 32, 64] isoLeaf35_6 := by
  change leaf7 strictRay35 (-1 : ℤ) ![0, 32, 0, 32] ![32, 64, 32, 64] none ![1, 1, 2, 1, 1, 1]
  decide +kernel

def isoSub35_0_13 : GridTree := .split 3 32 isoLeaf35_7 isoLeaf35_6
theorem isoSub35_0_13_ok : tree7 strictRay35 (-1 : ℤ) ![0, 32, 0, 0] ![32, 64, 32, 64] isoSub35_0_13 := by
  change (![0, 32, 0, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![32, 64, 32, 64] : IV) (3 : I) ∧
    tree7 strictRay35 (-1 : ℤ) ![0, 32, 0, 0] (Function.update ![32, 64, 32, 64] (3 : I) 32) isoLeaf35_7 ∧
    tree7 strictRay35 (-1 : ℤ) (Function.update ![0, 32, 0, 0] (3 : I) 32) ![32, 64, 32, 64] isoLeaf35_6
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 32, 64] : IV) (3 : I) 32 = ![32, 64, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf35_7_ok
  · have eq : Function.update (![0, 32, 0, 0] : IV) (3 : I) 32 = ![0, 32, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf35_6_ok

def isoLeaf35_5 : GridTree := .leaf none ![1, 1, 2, 1, 1, 1]
theorem isoLeaf35_5_ok : tree7 strictRay35 (-1 : ℤ) ![0, 32, 32, 0] ![32, 64, 64, 64] isoLeaf35_5 := by
  change leaf7 strictRay35 (-1 : ℤ) ![0, 32, 32, 0] ![32, 64, 64, 64] none ![1, 1, 2, 1, 1, 1]
  decide +kernel

def isoSub35_0_15 : GridTree := .split 2 32 isoSub35_0_13 isoLeaf35_5
theorem isoSub35_0_15_ok : tree7 strictRay35 (-1 : ℤ) ![0, 32, 0, 0] ![32, 64, 64, 64] isoSub35_0_15 := by
  change (![0, 32, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![32, 64, 64, 64] : IV) (2 : I) ∧
    tree7 strictRay35 (-1 : ℤ) ![0, 32, 0, 0] (Function.update ![32, 64, 64, 64] (2 : I) 32) isoSub35_0_13 ∧
    tree7 strictRay35 (-1 : ℤ) (Function.update ![0, 32, 0, 0] (2 : I) 32) ![32, 64, 64, 64] isoLeaf35_5
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 64] : IV) (2 : I) 32 = ![32, 64, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub35_0_13_ok
  · have eq : Function.update (![0, 32, 0, 0] : IV) (2 : I) 32 = ![0, 32, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf35_5_ok

def isoSub35_0_16 : GridTree := .split 1 32 isoSub35_0_10 isoSub35_0_15
theorem isoSub35_0_16_ok : tree7 strictRay35 (-1 : ℤ) ![0, 0, 0, 0] ![32, 64, 64, 64] isoSub35_0_16 := by
  change (![0, 0, 0, 0] : IV) (1 : I) ≤ 32 ∧ 32 ≤ (![32, 64, 64, 64] : IV) (1 : I) ∧
    tree7 strictRay35 (-1 : ℤ) ![0, 0, 0, 0] (Function.update ![32, 64, 64, 64] (1 : I) 32) isoSub35_0_10 ∧
    tree7 strictRay35 (-1 : ℤ) (Function.update ![0, 0, 0, 0] (1 : I) 32) ![32, 64, 64, 64] isoSub35_0_15
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 64] : IV) (1 : I) 32 = ![32, 32, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub35_0_10_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (1 : I) 32 = ![0, 32, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub35_0_15_ok

def isoLeaf35_4 : GridTree := .leaf none ![0, 2, 2, 2, 2, 1]
theorem isoLeaf35_4_ok : tree7 strictRay35 (-1 : ℤ) ![32, 0, 0, 0] ![64, 32, 32, 32] isoLeaf35_4 := by
  change leaf7 strictRay35 (-1 : ℤ) ![32, 0, 0, 0] ![64, 32, 32, 32] none ![0, 2, 2, 2, 2, 1]
  decide +kernel

def isoLeaf35_3 : GridTree := .leaf none ![1, 1, 2, 1, 1, 1]
theorem isoLeaf35_3_ok : tree7 strictRay35 (-1 : ℤ) ![32, 0, 0, 32] ![64, 32, 32, 64] isoLeaf35_3 := by
  change leaf7 strictRay35 (-1 : ℤ) ![32, 0, 0, 32] ![64, 32, 32, 64] none ![1, 1, 2, 1, 1, 1]
  decide +kernel

def isoSub35_0_19 : GridTree := .split 3 32 isoLeaf35_4 isoLeaf35_3
theorem isoSub35_0_19_ok : tree7 strictRay35 (-1 : ℤ) ![32, 0, 0, 0] ![64, 32, 32, 64] isoSub35_0_19 := by
  change (![32, 0, 0, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![64, 32, 32, 64] : IV) (3 : I) ∧
    tree7 strictRay35 (-1 : ℤ) ![32, 0, 0, 0] (Function.update ![64, 32, 32, 64] (3 : I) 32) isoLeaf35_4 ∧
    tree7 strictRay35 (-1 : ℤ) (Function.update ![32, 0, 0, 0] (3 : I) 32) ![64, 32, 32, 64] isoLeaf35_3
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 32, 64] : IV) (3 : I) 32 = ![64, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf35_4_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (3 : I) 32 = ![32, 0, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf35_3_ok

def isoLeaf35_2 : GridTree := .leaf none ![1, 1, 2, 1, 1, 1]
theorem isoLeaf35_2_ok : tree7 strictRay35 (-1 : ℤ) ![32, 0, 32, 0] ![64, 32, 64, 64] isoLeaf35_2 := by
  change leaf7 strictRay35 (-1 : ℤ) ![32, 0, 32, 0] ![64, 32, 64, 64] none ![1, 1, 2, 1, 1, 1]
  decide +kernel

def isoSub35_0_21 : GridTree := .split 2 32 isoSub35_0_19 isoLeaf35_2
theorem isoSub35_0_21_ok : tree7 strictRay35 (-1 : ℤ) ![32, 0, 0, 0] ![64, 32, 64, 64] isoSub35_0_21 := by
  change (![32, 0, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![64, 32, 64, 64] : IV) (2 : I) ∧
    tree7 strictRay35 (-1 : ℤ) ![32, 0, 0, 0] (Function.update ![64, 32, 64, 64] (2 : I) 32) isoSub35_0_19 ∧
    tree7 strictRay35 (-1 : ℤ) (Function.update ![32, 0, 0, 0] (2 : I) 32) ![64, 32, 64, 64] isoLeaf35_2
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 32, 64, 64] : IV) (2 : I) 32 = ![64, 32, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub35_0_19_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (2 : I) 32 = ![32, 0, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf35_2_ok

def isoLeaf35_1 : GridTree := .leaf none ![1, 1, 2, 1, 1, 1]
theorem isoLeaf35_1_ok : tree7 strictRay35 (-1 : ℤ) ![32, 32, 0, 0] ![64, 64, 32, 64] isoLeaf35_1 := by
  change leaf7 strictRay35 (-1 : ℤ) ![32, 32, 0, 0] ![64, 64, 32, 64] none ![1, 1, 2, 1, 1, 1]
  decide +kernel

def isoLeaf35_0 : GridTree := .leaf none ![2, 1, 1, 0, 1, 1]
theorem isoLeaf35_0_ok : tree7 strictRay35 (-1 : ℤ) ![32, 32, 32, 0] ![64, 64, 64, 64] isoLeaf35_0 := by
  change leaf7 strictRay35 (-1 : ℤ) ![32, 32, 32, 0] ![64, 64, 64, 64] none ![2, 1, 1, 0, 1, 1]
  decide +kernel

def isoSub35_0_24 : GridTree := .split 2 32 isoLeaf35_1 isoLeaf35_0
theorem isoSub35_0_24_ok : tree7 strictRay35 (-1 : ℤ) ![32, 32, 0, 0] ![64, 64, 64, 64] isoSub35_0_24 := by
  change (![32, 32, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (2 : I) ∧
    tree7 strictRay35 (-1 : ℤ) ![32, 32, 0, 0] (Function.update ![64, 64, 64, 64] (2 : I) 32) isoLeaf35_1 ∧
    tree7 strictRay35 (-1 : ℤ) (Function.update ![32, 32, 0, 0] (2 : I) 32) ![64, 64, 64, 64] isoLeaf35_0
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (2 : I) 32 = ![64, 64, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf35_1_ok
  · have eq : Function.update (![32, 32, 0, 0] : IV) (2 : I) 32 = ![32, 32, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf35_0_ok

def isoSub35_0_25 : GridTree := .split 1 32 isoSub35_0_21 isoSub35_0_24
theorem isoSub35_0_25_ok : tree7 strictRay35 (-1 : ℤ) ![32, 0, 0, 0] ![64, 64, 64, 64] isoSub35_0_25 := by
  change (![32, 0, 0, 0] : IV) (1 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (1 : I) ∧
    tree7 strictRay35 (-1 : ℤ) ![32, 0, 0, 0] (Function.update ![64, 64, 64, 64] (1 : I) 32) isoSub35_0_21 ∧
    tree7 strictRay35 (-1 : ℤ) (Function.update ![32, 0, 0, 0] (1 : I) 32) ![64, 64, 64, 64] isoSub35_0_24
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (1 : I) 32 = ![64, 32, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub35_0_21_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (1 : I) 32 = ![32, 32, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub35_0_24_ok

def isoSub35_0_26 : GridTree := .split 0 32 isoSub35_0_16 isoSub35_0_25
theorem isoSub35_0_26_ok : tree7 strictRay35 (-1 : ℤ) ![0, 0, 0, 0] ![64, 64, 64, 64] isoSub35_0_26 := by
  change (![0, 0, 0, 0] : IV) (0 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (0 : I) ∧
    tree7 strictRay35 (-1 : ℤ) ![0, 0, 0, 0] (Function.update ![64, 64, 64, 64] (0 : I) 32) isoSub35_0_16 ∧
    tree7 strictRay35 (-1 : ℤ) (Function.update ![0, 0, 0, 0] (0 : I) 32) ![64, 64, 64, 64] isoSub35_0_25
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (0 : I) 32 = ![32, 64, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub35_0_16_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (0 : I) 32 = ![32, 0, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub35_0_25_ok

end MathProofs.ConcaveCoverage.Box
