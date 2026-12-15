import MathProofs.ThreeWiseEquality.Ray25

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf25_34 : GridTree := .leaf (some (3 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf25_34_ok : tree7 strictRay25 (2 : ℤ) ![0, 32, 0, 0] ![32, 64, 32, 32] isoLeaf25_34 := by
  change leaf7 strictRay25 (2 : ℤ) ![0, 32, 0, 0] ![32, 64, 32, 32] (some (3 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf25_33 : GridTree := .leaf (some (9 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf25_33_ok : tree7 strictRay25 (2 : ℤ) ![0, 32, 0, 32] ![16, 64, 32, 64] isoLeaf25_33 := by
  change leaf7 strictRay25 (2 : ℤ) ![0, 32, 0, 32] ![16, 64, 32, 64] (some (9 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf25_32 : GridTree := .leaf (some (10 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf25_32_ok : tree7 strictRay25 (2 : ℤ) ![16, 32, 0, 32] ![32, 48, 32, 64] isoLeaf25_32 := by
  change leaf7 strictRay25 (2 : ℤ) ![16, 32, 0, 32] ![32, 48, 32, 64] (some (10 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf25_31 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf25_31_ok : tree7 strictRay25 (2 : ℤ) ![16, 48, 0, 32] ![32, 64, 32, 64] isoLeaf25_31 := by
  change leaf7 strictRay25 (2 : ℤ) ![16, 48, 0, 32] ![32, 64, 32, 64] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub25_1_4 : GridTree := .split 1 48 isoLeaf25_32 isoLeaf25_31
theorem isoSub25_1_4_ok : tree7 strictRay25 (2 : ℤ) ![16, 32, 0, 32] ![32, 64, 32, 64] isoSub25_1_4 := by
  change (![16, 32, 0, 32] : IV) (1 : I) ≤ 48 ∧ 48 ≤ (![32, 64, 32, 64] : IV) (1 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![16, 32, 0, 32] (Function.update ![32, 64, 32, 64] (1 : I) 48) isoLeaf25_32 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![16, 32, 0, 32] (1 : I) 48) ![32, 64, 32, 64] isoLeaf25_31
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 32, 64] : IV) (1 : I) 48 = ![32, 48, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_32_ok
  · have eq : Function.update (![16, 32, 0, 32] : IV) (1 : I) 48 = ![16, 48, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_31_ok

def isoSub25_1_5 : GridTree := .split 0 16 isoLeaf25_33 isoSub25_1_4
theorem isoSub25_1_5_ok : tree7 strictRay25 (2 : ℤ) ![0, 32, 0, 32] ![32, 64, 32, 64] isoSub25_1_5 := by
  change (![0, 32, 0, 32] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 64, 32, 64] : IV) (0 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![0, 32, 0, 32] (Function.update ![32, 64, 32, 64] (0 : I) 16) isoLeaf25_33 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![0, 32, 0, 32] (0 : I) 16) ![32, 64, 32, 64] isoSub25_1_4
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 32, 64] : IV) (0 : I) 16 = ![16, 64, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_33_ok
  · have eq : Function.update (![0, 32, 0, 32] : IV) (0 : I) 16 = ![16, 32, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_1_4_ok

def isoSub25_1_6 : GridTree := .split 3 32 isoLeaf25_34 isoSub25_1_5
theorem isoSub25_1_6_ok : tree7 strictRay25 (2 : ℤ) ![0, 32, 0, 0] ![32, 64, 32, 64] isoSub25_1_6 := by
  change (![0, 32, 0, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![32, 64, 32, 64] : IV) (3 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![0, 32, 0, 0] (Function.update ![32, 64, 32, 64] (3 : I) 32) isoLeaf25_34 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![0, 32, 0, 0] (3 : I) 32) ![32, 64, 32, 64] isoSub25_1_5
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 32, 64] : IV) (3 : I) 32 = ![32, 64, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_34_ok
  · have eq : Function.update (![0, 32, 0, 0] : IV) (3 : I) 32 = ![0, 32, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_1_5_ok

def isoLeaf25_30 : GridTree := .leaf (some (9 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf25_30_ok : tree7 strictRay25 (2 : ℤ) ![0, 32, 32, 0] ![16, 64, 64, 32] isoLeaf25_30 := by
  change leaf7 strictRay25 (2 : ℤ) ![0, 32, 32, 0] ![16, 64, 64, 32] (some (9 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf25_29 : GridTree := .leaf (some (9 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf25_29_ok : tree7 strictRay25 (2 : ℤ) ![16, 32, 32, 0] ![32, 48, 64, 32] isoLeaf25_29 := by
  change leaf7 strictRay25 (2 : ℤ) ![16, 32, 32, 0] ![32, 48, 64, 32] (some (9 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf25_28 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf25_28_ok : tree7 strictRay25 (2 : ℤ) ![16, 48, 32, 0] ![32, 64, 64, 32] isoLeaf25_28 := by
  change leaf7 strictRay25 (2 : ℤ) ![16, 48, 32, 0] ![32, 64, 64, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub25_1_10 : GridTree := .split 1 48 isoLeaf25_29 isoLeaf25_28
theorem isoSub25_1_10_ok : tree7 strictRay25 (2 : ℤ) ![16, 32, 32, 0] ![32, 64, 64, 32] isoSub25_1_10 := by
  change (![16, 32, 32, 0] : IV) (1 : I) ≤ 48 ∧ 48 ≤ (![32, 64, 64, 32] : IV) (1 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![16, 32, 32, 0] (Function.update ![32, 64, 64, 32] (1 : I) 48) isoLeaf25_29 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![16, 32, 32, 0] (1 : I) 48) ![32, 64, 64, 32] isoLeaf25_28
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 32] : IV) (1 : I) 48 = ![32, 48, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_29_ok
  · have eq : Function.update (![16, 32, 32, 0] : IV) (1 : I) 48 = ![16, 48, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_28_ok

def isoSub25_1_11 : GridTree := .split 0 16 isoLeaf25_30 isoSub25_1_10
theorem isoSub25_1_11_ok : tree7 strictRay25 (2 : ℤ) ![0, 32, 32, 0] ![32, 64, 64, 32] isoSub25_1_11 := by
  change (![0, 32, 32, 0] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 64, 64, 32] : IV) (0 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![0, 32, 32, 0] (Function.update ![32, 64, 64, 32] (0 : I) 16) isoLeaf25_30 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![0, 32, 32, 0] (0 : I) 16) ![32, 64, 64, 32] isoSub25_1_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 32] : IV) (0 : I) 16 = ![16, 64, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_30_ok
  · have eq : Function.update (![0, 32, 32, 0] : IV) (0 : I) 16 = ![16, 32, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_1_10_ok

def isoLeaf25_27 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf25_27_ok : tree7 strictRay25 (2 : ℤ) ![0, 32, 32, 32] ![16, 48, 48, 64] isoLeaf25_27 := by
  change leaf7 strictRay25 (2 : ℤ) ![0, 32, 32, 32] ![16, 48, 48, 64] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf25_26 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf25_26_ok : tree7 strictRay25 (2 : ℤ) ![0, 32, 48, 32] ![16, 48, 64, 64] isoLeaf25_26 := by
  change leaf7 strictRay25 (2 : ℤ) ![0, 32, 48, 32] ![16, 48, 64, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub25_1_14 : GridTree := .split 2 48 isoLeaf25_27 isoLeaf25_26
theorem isoSub25_1_14_ok : tree7 strictRay25 (2 : ℤ) ![0, 32, 32, 32] ![16, 48, 64, 64] isoSub25_1_14 := by
  change (![0, 32, 32, 32] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![16, 48, 64, 64] : IV) (2 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![0, 32, 32, 32] (Function.update ![16, 48, 64, 64] (2 : I) 48) isoLeaf25_27 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![0, 32, 32, 32] (2 : I) 48) ![16, 48, 64, 64] isoLeaf25_26
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 48, 64, 64] : IV) (2 : I) 48 = ![16, 48, 48, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_27_ok
  · have eq : Function.update (![0, 32, 32, 32] : IV) (2 : I) 48 = ![0, 32, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_26_ok

def isoLeaf25_25 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf25_25_ok : tree7 strictRay25 (2 : ℤ) ![0, 48, 32, 32] ![16, 64, 64, 64] isoLeaf25_25 := by
  change leaf7 strictRay25 (2 : ℤ) ![0, 48, 32, 32] ![16, 64, 64, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub25_1_16 : GridTree := .split 1 48 isoSub25_1_14 isoLeaf25_25
theorem isoSub25_1_16_ok : tree7 strictRay25 (2 : ℤ) ![0, 32, 32, 32] ![16, 64, 64, 64] isoSub25_1_16 := by
  change (![0, 32, 32, 32] : IV) (1 : I) ≤ 48 ∧ 48 ≤ (![16, 64, 64, 64] : IV) (1 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![0, 32, 32, 32] (Function.update ![16, 64, 64, 64] (1 : I) 48) isoSub25_1_14 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![0, 32, 32, 32] (1 : I) 48) ![16, 64, 64, 64] isoLeaf25_25
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 64, 64, 64] : IV) (1 : I) 48 = ![16, 48, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_1_14_ok
  · have eq : Function.update (![0, 32, 32, 32] : IV) (1 : I) 48 = ![0, 48, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_25_ok

def isoLeaf25_24 : GridTree := .leaf (some (9 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf25_24_ok : tree7 strictRay25 (2 : ℤ) ![16, 32, 32, 32] ![32, 64, 64, 64] isoLeaf25_24 := by
  change leaf7 strictRay25 (2 : ℤ) ![16, 32, 32, 32] ![32, 64, 64, 64] (some (9 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub25_1_18 : GridTree := .split 0 16 isoSub25_1_16 isoLeaf25_24
theorem isoSub25_1_18_ok : tree7 strictRay25 (2 : ℤ) ![0, 32, 32, 32] ![32, 64, 64, 64] isoSub25_1_18 := by
  change (![0, 32, 32, 32] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 64, 64, 64] : IV) (0 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![0, 32, 32, 32] (Function.update ![32, 64, 64, 64] (0 : I) 16) isoSub25_1_16 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![0, 32, 32, 32] (0 : I) 16) ![32, 64, 64, 64] isoLeaf25_24
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 64] : IV) (0 : I) 16 = ![16, 64, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_1_16_ok
  · have eq : Function.update (![0, 32, 32, 32] : IV) (0 : I) 16 = ![16, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_24_ok

def isoSub25_1_19 : GridTree := .split 3 32 isoSub25_1_11 isoSub25_1_18
theorem isoSub25_1_19_ok : tree7 strictRay25 (2 : ℤ) ![0, 32, 32, 0] ![32, 64, 64, 64] isoSub25_1_19 := by
  change (![0, 32, 32, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![32, 64, 64, 64] : IV) (3 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![0, 32, 32, 0] (Function.update ![32, 64, 64, 64] (3 : I) 32) isoSub25_1_11 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![0, 32, 32, 0] (3 : I) 32) ![32, 64, 64, 64] isoSub25_1_18
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 64] : IV) (3 : I) 32 = ![32, 64, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_1_11_ok
  · have eq : Function.update (![0, 32, 32, 0] : IV) (3 : I) 32 = ![0, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_1_18_ok

def isoSub25_1_20 : GridTree := .split 2 32 isoSub25_1_6 isoSub25_1_19
theorem isoSub25_1_20_ok : tree7 strictRay25 (2 : ℤ) ![0, 32, 0, 0] ![32, 64, 64, 64] isoSub25_1_20 := by
  change (![0, 32, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![32, 64, 64, 64] : IV) (2 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![0, 32, 0, 0] (Function.update ![32, 64, 64, 64] (2 : I) 32) isoSub25_1_6 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![0, 32, 0, 0] (2 : I) 32) ![32, 64, 64, 64] isoSub25_1_19
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 64] : IV) (2 : I) 32 = ![32, 64, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_1_6_ok
  · have eq : Function.update (![0, 32, 0, 0] : IV) (2 : I) 32 = ![0, 32, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_1_19_ok

end MathProofs.ConcaveCoverage.Box
