import MathProofs.ThreeWiseEquality.Ray25

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf25_41 : GridTree := .leaf (some (15 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf25_41_ok : tree7 strictRay25 (2 : ℤ) ![0, 0, 0, 0] ![32, 32, 32, 32] isoLeaf25_41 := by
  change leaf7 strictRay25 (2 : ℤ) ![0, 0, 0, 0] ![32, 32, 32, 32] (some (15 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf25_40 : GridTree := .leaf (some (6 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf25_40_ok : tree7 strictRay25 (2 : ℤ) ![0, 0, 0, 32] ![32, 32, 32, 64] isoLeaf25_40 := by
  change leaf7 strictRay25 (2 : ℤ) ![0, 0, 0, 32] ![32, 32, 32, 64] (some (6 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoSub25_0_2 : GridTree := .split 3 32 isoLeaf25_41 isoLeaf25_40
theorem isoSub25_0_2_ok : tree7 strictRay25 (2 : ℤ) ![0, 0, 0, 0] ![32, 32, 32, 64] isoSub25_0_2 := by
  change (![0, 0, 0, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![32, 32, 32, 64] : IV) (3 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![0, 0, 0, 0] (Function.update ![32, 32, 32, 64] (3 : I) 32) isoLeaf25_41 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![0, 0, 0, 0] (3 : I) 32) ![32, 32, 32, 64] isoLeaf25_40
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 64] : IV) (3 : I) 32 = ![32, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_41_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (3 : I) 32 = ![0, 0, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_40_ok

def isoLeaf25_39 : GridTree := .leaf (some (5 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf25_39_ok : tree7 strictRay25 (2 : ℤ) ![0, 0, 32, 0] ![32, 32, 64, 32] isoLeaf25_39 := by
  change leaf7 strictRay25 (2 : ℤ) ![0, 0, 32, 0] ![32, 32, 64, 32] (some (5 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf25_38 : GridTree := .leaf (some (9 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf25_38_ok : tree7 strictRay25 (2 : ℤ) ![0, 0, 32, 32] ![16, 32, 64, 64] isoLeaf25_38 := by
  change leaf7 strictRay25 (2 : ℤ) ![0, 0, 32, 32] ![16, 32, 64, 64] (some (9 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf25_37 : GridTree := .leaf (some (5 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf25_37_ok : tree7 strictRay25 (2 : ℤ) ![16, 0, 32, 32] ![32, 16, 64, 64] isoLeaf25_37 := by
  change leaf7 strictRay25 (2 : ℤ) ![16, 0, 32, 32] ![32, 16, 64, 64] (some (5 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf25_36 : GridTree := .leaf (some (0 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf25_36_ok : tree7 strictRay25 (2 : ℤ) ![16, 16, 32, 32] ![32, 32, 48, 64] isoLeaf25_36 := by
  change leaf7 strictRay25 (2 : ℤ) ![16, 16, 32, 32] ![32, 32, 48, 64] (some (0 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf25_35 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf25_35_ok : tree7 strictRay25 (2 : ℤ) ![16, 16, 48, 32] ![32, 32, 64, 64] isoLeaf25_35 := by
  change leaf7 strictRay25 (2 : ℤ) ![16, 16, 48, 32] ![32, 32, 64, 64] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub25_0_8 : GridTree := .split 2 48 isoLeaf25_36 isoLeaf25_35
theorem isoSub25_0_8_ok : tree7 strictRay25 (2 : ℤ) ![16, 16, 32, 32] ![32, 32, 64, 64] isoSub25_0_8 := by
  change (![16, 16, 32, 32] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![32, 32, 64, 64] : IV) (2 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![16, 16, 32, 32] (Function.update ![32, 32, 64, 64] (2 : I) 48) isoLeaf25_36 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![16, 16, 32, 32] (2 : I) 48) ![32, 32, 64, 64] isoLeaf25_35
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 64] : IV) (2 : I) 48 = ![32, 32, 48, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_36_ok
  · have eq : Function.update (![16, 16, 32, 32] : IV) (2 : I) 48 = ![16, 16, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_35_ok

def isoSub25_0_9 : GridTree := .split 1 16 isoLeaf25_37 isoSub25_0_8
theorem isoSub25_0_9_ok : tree7 strictRay25 (2 : ℤ) ![16, 0, 32, 32] ![32, 32, 64, 64] isoSub25_0_9 := by
  change (![16, 0, 32, 32] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 64, 64] : IV) (1 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![16, 0, 32, 32] (Function.update ![32, 32, 64, 64] (1 : I) 16) isoLeaf25_37 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![16, 0, 32, 32] (1 : I) 16) ![32, 32, 64, 64] isoSub25_0_8
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 64] : IV) (1 : I) 16 = ![32, 16, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_37_ok
  · have eq : Function.update (![16, 0, 32, 32] : IV) (1 : I) 16 = ![16, 16, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_0_8_ok

def isoSub25_0_10 : GridTree := .split 0 16 isoLeaf25_38 isoSub25_0_9
theorem isoSub25_0_10_ok : tree7 strictRay25 (2 : ℤ) ![0, 0, 32, 32] ![32, 32, 64, 64] isoSub25_0_10 := by
  change (![0, 0, 32, 32] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 64, 64] : IV) (0 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![0, 0, 32, 32] (Function.update ![32, 32, 64, 64] (0 : I) 16) isoLeaf25_38 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![0, 0, 32, 32] (0 : I) 16) ![32, 32, 64, 64] isoSub25_0_9
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 64] : IV) (0 : I) 16 = ![16, 32, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_38_ok
  · have eq : Function.update (![0, 0, 32, 32] : IV) (0 : I) 16 = ![16, 0, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_0_9_ok

def isoSub25_0_11 : GridTree := .split 3 32 isoLeaf25_39 isoSub25_0_10
theorem isoSub25_0_11_ok : tree7 strictRay25 (2 : ℤ) ![0, 0, 32, 0] ![32, 32, 64, 64] isoSub25_0_11 := by
  change (![0, 0, 32, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![32, 32, 64, 64] : IV) (3 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![0, 0, 32, 0] (Function.update ![32, 32, 64, 64] (3 : I) 32) isoLeaf25_39 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![0, 0, 32, 0] (3 : I) 32) ![32, 32, 64, 64] isoSub25_0_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 64] : IV) (3 : I) 32 = ![32, 32, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf25_39_ok
  · have eq : Function.update (![0, 0, 32, 0] : IV) (3 : I) 32 = ![0, 0, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_0_10_ok

def isoSub25_0_12 : GridTree := .split 2 32 isoSub25_0_2 isoSub25_0_11
theorem isoSub25_0_12_ok : tree7 strictRay25 (2 : ℤ) ![0, 0, 0, 0] ![32, 32, 64, 64] isoSub25_0_12 := by
  change (![0, 0, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![32, 32, 64, 64] : IV) (2 : I) ∧
    tree7 strictRay25 (2 : ℤ) ![0, 0, 0, 0] (Function.update ![32, 32, 64, 64] (2 : I) 32) isoSub25_0_2 ∧
    tree7 strictRay25 (2 : ℤ) (Function.update ![0, 0, 0, 0] (2 : I) 32) ![32, 32, 64, 64] isoSub25_0_11
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 64] : IV) (2 : I) 32 = ![32, 32, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_0_2_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (2 : I) 32 = ![0, 0, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub25_0_11_ok

end MathProofs.ConcaveCoverage.Box
