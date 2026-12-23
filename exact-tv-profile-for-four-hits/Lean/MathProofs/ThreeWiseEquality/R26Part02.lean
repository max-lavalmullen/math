import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_286 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_286_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 0, 0] ![32, 32, 16, 16] isoLeaf26_286 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 16, 0, 0] ![32, 32, 16, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_285 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_285_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 0, 16] ![24, 32, 16, 32] isoLeaf26_285 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 16, 0, 16] ![24, 32, 16, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_284 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_284_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 0, 16] ![32, 24, 16, 32] isoLeaf26_284 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 16, 0, 16] ![32, 24, 16, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_283 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_283_ok : tree7 strictRay26 (1 : ℤ) ![24, 24, 0, 16] ![32, 32, 8, 32] isoLeaf26_283 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 24, 0, 16] ![32, 32, 8, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_282 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_282_ok : tree7 strictRay26 (1 : ℤ) ![24, 24, 8, 16] ![32, 32, 16, 24] isoLeaf26_282 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 24, 8, 16] ![32, 32, 16, 24] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_281 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_281_ok : tree7 strictRay26 (1 : ℤ) ![24, 24, 8, 24] ![28, 32, 16, 32] isoLeaf26_281 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 24, 8, 24] ![28, 32, 16, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_280 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_280_ok : tree7 strictRay26 (1 : ℤ) ![28, 24, 8, 24] ![32, 28, 16, 32] isoLeaf26_280 := by
  change leaf7 strictRay26 (1 : ℤ) ![28, 24, 8, 24] ![32, 28, 16, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_279 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_279_ok : tree7 strictRay26 (1 : ℤ) ![28, 28, 8, 24] ![32, 32, 12, 32] isoLeaf26_279 := by
  change leaf7 strictRay26 (1 : ℤ) ![28, 28, 8, 24] ![32, 32, 12, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_278 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_278_ok : tree7 strictRay26 (1 : ℤ) ![28, 28, 12, 24] ![32, 32, 16, 32] isoLeaf26_278 := by
  change leaf7 strictRay26 (1 : ℤ) ![28, 28, 12, 24] ![32, 32, 16, 32] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_2_9 : GridTree := .split 2 12 isoLeaf26_279 isoLeaf26_278
theorem isoSub26_2_9_ok : tree7 strictRay26 (1 : ℤ) ![28, 28, 8, 24] ![32, 32, 16, 32] isoSub26_2_9 := by
  change (![28, 28, 8, 24] : IV) (2 : I) ≤ 12 ∧ 12 ≤ (![32, 32, 16, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![28, 28, 8, 24] (Function.update ![32, 32, 16, 32] (2 : I) 12) isoLeaf26_279 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![28, 28, 8, 24] (2 : I) 12) ![32, 32, 16, 32] isoLeaf26_278
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 16, 32] : IV) (2 : I) 12 = ![32, 32, 12, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_279_ok
  · have eq : Function.update (![28, 28, 8, 24] : IV) (2 : I) 12 = ![28, 28, 12, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_278_ok

def isoSub26_2_10 : GridTree := .split 1 28 isoLeaf26_280 isoSub26_2_9
theorem isoSub26_2_10_ok : tree7 strictRay26 (1 : ℤ) ![28, 24, 8, 24] ![32, 32, 16, 32] isoSub26_2_10 := by
  change (![28, 24, 8, 24] : IV) (1 : I) ≤ 28 ∧ 28 ≤ (![32, 32, 16, 32] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![28, 24, 8, 24] (Function.update ![32, 32, 16, 32] (1 : I) 28) isoLeaf26_280 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![28, 24, 8, 24] (1 : I) 28) ![32, 32, 16, 32] isoSub26_2_9
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 16, 32] : IV) (1 : I) 28 = ![32, 28, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_280_ok
  · have eq : Function.update (![28, 24, 8, 24] : IV) (1 : I) 28 = ![28, 28, 8, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_2_9_ok

def isoSub26_2_11 : GridTree := .split 0 28 isoLeaf26_281 isoSub26_2_10
theorem isoSub26_2_11_ok : tree7 strictRay26 (1 : ℤ) ![24, 24, 8, 24] ![32, 32, 16, 32] isoSub26_2_11 := by
  change (![24, 24, 8, 24] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 32, 16, 32] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 24, 8, 24] (Function.update ![32, 32, 16, 32] (0 : I) 28) isoLeaf26_281 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 24, 8, 24] (0 : I) 28) ![32, 32, 16, 32] isoSub26_2_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 16, 32] : IV) (0 : I) 28 = ![28, 32, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_281_ok
  · have eq : Function.update (![24, 24, 8, 24] : IV) (0 : I) 28 = ![28, 24, 8, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_2_10_ok

def isoSub26_2_12 : GridTree := .split 3 24 isoLeaf26_282 isoSub26_2_11
theorem isoSub26_2_12_ok : tree7 strictRay26 (1 : ℤ) ![24, 24, 8, 16] ![32, 32, 16, 32] isoSub26_2_12 := by
  change (![24, 24, 8, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 16, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 24, 8, 16] (Function.update ![32, 32, 16, 32] (3 : I) 24) isoLeaf26_282 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 24, 8, 16] (3 : I) 24) ![32, 32, 16, 32] isoSub26_2_11
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 16, 32] : IV) (3 : I) 24 = ![32, 32, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_282_ok
  · have eq : Function.update (![24, 24, 8, 16] : IV) (3 : I) 24 = ![24, 24, 8, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_2_11_ok

def isoSub26_2_13 : GridTree := .split 2 8 isoLeaf26_283 isoSub26_2_12
theorem isoSub26_2_13_ok : tree7 strictRay26 (1 : ℤ) ![24, 24, 0, 16] ![32, 32, 16, 32] isoSub26_2_13 := by
  change (![24, 24, 0, 16] : IV) (2 : I) ≤ 8 ∧ 8 ≤ (![32, 32, 16, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 24, 0, 16] (Function.update ![32, 32, 16, 32] (2 : I) 8) isoLeaf26_283 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 24, 0, 16] (2 : I) 8) ![32, 32, 16, 32] isoSub26_2_12
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 16, 32] : IV) (2 : I) 8 = ![32, 32, 8, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_283_ok
  · have eq : Function.update (![24, 24, 0, 16] : IV) (2 : I) 8 = ![24, 24, 8, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_2_12_ok

def isoSub26_2_14 : GridTree := .split 1 24 isoLeaf26_284 isoSub26_2_13
theorem isoSub26_2_14_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 0, 16] ![32, 32, 16, 32] isoSub26_2_14 := by
  change (![24, 16, 0, 16] : IV) (1 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 16, 32] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 16, 0, 16] (Function.update ![32, 32, 16, 32] (1 : I) 24) isoLeaf26_284 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 16, 0, 16] (1 : I) 24) ![32, 32, 16, 32] isoSub26_2_13
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 16, 32] : IV) (1 : I) 24 = ![32, 24, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_284_ok
  · have eq : Function.update (![24, 16, 0, 16] : IV) (1 : I) 24 = ![24, 24, 0, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_2_13_ok

def isoSub26_2_15 : GridTree := .split 0 24 isoLeaf26_285 isoSub26_2_14
theorem isoSub26_2_15_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 0, 16] ![32, 32, 16, 32] isoSub26_2_15 := by
  change (![16, 16, 0, 16] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 16, 32] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 16, 0, 16] (Function.update ![32, 32, 16, 32] (0 : I) 24) isoLeaf26_285 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 16, 0, 16] (0 : I) 24) ![32, 32, 16, 32] isoSub26_2_14
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 16, 32] : IV) (0 : I) 24 = ![24, 32, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_285_ok
  · have eq : Function.update (![16, 16, 0, 16] : IV) (0 : I) 24 = ![24, 16, 0, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_2_14_ok

def isoSub26_2_16 : GridTree := .split 3 16 isoLeaf26_286 isoSub26_2_15
theorem isoSub26_2_16_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 0, 0] ![32, 32, 16, 32] isoSub26_2_16 := by
  change (![16, 16, 0, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 16, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 16, 0, 0] (Function.update ![32, 32, 16, 32] (3 : I) 16) isoLeaf26_286 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 16, 0, 0] (3 : I) 16) ![32, 32, 16, 32] isoSub26_2_15
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 16, 32] : IV) (3 : I) 16 = ![32, 32, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_286_ok
  · have eq : Function.update (![16, 16, 0, 0] : IV) (3 : I) 16 = ![16, 16, 0, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_2_15_ok

end MathProofs.ConcaveCoverage.Box
