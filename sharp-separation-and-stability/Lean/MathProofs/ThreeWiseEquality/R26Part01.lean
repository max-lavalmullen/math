import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_296 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_296_ok : tree7 strictRay26 (1 : ℤ) ![16, 0, 0, 0] ![32, 16, 16, 32] isoLeaf26_296 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 0, 0, 0] ![32, 16, 16, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_295 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_295_ok : tree7 strictRay26 (1 : ℤ) ![16, 0, 16, 0] ![32, 16, 32, 16] isoLeaf26_295 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 0, 16, 0] ![32, 16, 32, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_294 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_294_ok : tree7 strictRay26 (1 : ℤ) ![16, 0, 16, 16] ![24, 16, 32, 32] isoLeaf26_294 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 0, 16, 16] ![24, 16, 32, 32] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_293 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_293_ok : tree7 strictRay26 (1 : ℤ) ![24, 0, 16, 16] ![32, 8, 32, 32] isoLeaf26_293 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 0, 16, 16] ![32, 8, 32, 32] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_292 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_292_ok : tree7 strictRay26 (1 : ℤ) ![24, 8, 16, 16] ![32, 16, 24, 32] isoLeaf26_292 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 8, 16, 16] ![32, 16, 24, 32] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_291 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_291_ok : tree7 strictRay26 (1 : ℤ) ![24, 8, 24, 16] ![32, 16, 32, 24] isoLeaf26_291 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 8, 24, 16] ![32, 16, 32, 24] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_290 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_290_ok : tree7 strictRay26 (1 : ℤ) ![24, 8, 24, 24] ![28, 16, 32, 32] isoLeaf26_290 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 8, 24, 24] ![28, 16, 32, 32] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_289 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_289_ok : tree7 strictRay26 (1 : ℤ) ![28, 8, 24, 24] ![32, 12, 32, 32] isoLeaf26_289 := by
  change leaf7 strictRay26 (1 : ℤ) ![28, 8, 24, 24] ![32, 12, 32, 32] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_288 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_288_ok : tree7 strictRay26 (1 : ℤ) ![28, 12, 24, 24] ![32, 16, 28, 32] isoLeaf26_288 := by
  change leaf7 strictRay26 (1 : ℤ) ![28, 12, 24, 24] ![32, 16, 28, 32] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_287 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_287_ok : tree7 strictRay26 (1 : ℤ) ![28, 12, 28, 24] ![32, 16, 32, 32] isoLeaf26_287 := by
  change leaf7 strictRay26 (1 : ℤ) ![28, 12, 28, 24] ![32, 16, 32, 32] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_1_10 : GridTree := .split 2 28 isoLeaf26_288 isoLeaf26_287
theorem isoSub26_1_10_ok : tree7 strictRay26 (1 : ℤ) ![28, 12, 24, 24] ![32, 16, 32, 32] isoSub26_1_10 := by
  change (![28, 12, 24, 24] : IV) (2 : I) ≤ 28 ∧ 28 ≤ (![32, 16, 32, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![28, 12, 24, 24] (Function.update ![32, 16, 32, 32] (2 : I) 28) isoLeaf26_288 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![28, 12, 24, 24] (2 : I) 28) ![32, 16, 32, 32] isoLeaf26_287
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 32, 32] : IV) (2 : I) 28 = ![32, 16, 28, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_288_ok
  · have eq : Function.update (![28, 12, 24, 24] : IV) (2 : I) 28 = ![28, 12, 28, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_287_ok

def isoSub26_1_11 : GridTree := .split 1 12 isoLeaf26_289 isoSub26_1_10
theorem isoSub26_1_11_ok : tree7 strictRay26 (1 : ℤ) ![28, 8, 24, 24] ![32, 16, 32, 32] isoSub26_1_11 := by
  change (![28, 8, 24, 24] : IV) (1 : I) ≤ 12 ∧ 12 ≤ (![32, 16, 32, 32] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![28, 8, 24, 24] (Function.update ![32, 16, 32, 32] (1 : I) 12) isoLeaf26_289 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![28, 8, 24, 24] (1 : I) 12) ![32, 16, 32, 32] isoSub26_1_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 32, 32] : IV) (1 : I) 12 = ![32, 12, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_289_ok
  · have eq : Function.update (![28, 8, 24, 24] : IV) (1 : I) 12 = ![28, 12, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_1_10_ok

def isoSub26_1_12 : GridTree := .split 0 28 isoLeaf26_290 isoSub26_1_11
theorem isoSub26_1_12_ok : tree7 strictRay26 (1 : ℤ) ![24, 8, 24, 24] ![32, 16, 32, 32] isoSub26_1_12 := by
  change (![24, 8, 24, 24] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 16, 32, 32] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 8, 24, 24] (Function.update ![32, 16, 32, 32] (0 : I) 28) isoLeaf26_290 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 8, 24, 24] (0 : I) 28) ![32, 16, 32, 32] isoSub26_1_11
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 32, 32] : IV) (0 : I) 28 = ![28, 16, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_290_ok
  · have eq : Function.update (![24, 8, 24, 24] : IV) (0 : I) 28 = ![28, 8, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_1_11_ok

def isoSub26_1_13 : GridTree := .split 3 24 isoLeaf26_291 isoSub26_1_12
theorem isoSub26_1_13_ok : tree7 strictRay26 (1 : ℤ) ![24, 8, 24, 16] ![32, 16, 32, 32] isoSub26_1_13 := by
  change (![24, 8, 24, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![32, 16, 32, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 8, 24, 16] (Function.update ![32, 16, 32, 32] (3 : I) 24) isoLeaf26_291 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 8, 24, 16] (3 : I) 24) ![32, 16, 32, 32] isoSub26_1_12
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 32, 32] : IV) (3 : I) 24 = ![32, 16, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_291_ok
  · have eq : Function.update (![24, 8, 24, 16] : IV) (3 : I) 24 = ![24, 8, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_1_12_ok

def isoSub26_1_14 : GridTree := .split 2 24 isoLeaf26_292 isoSub26_1_13
theorem isoSub26_1_14_ok : tree7 strictRay26 (1 : ℤ) ![24, 8, 16, 16] ![32, 16, 32, 32] isoSub26_1_14 := by
  change (![24, 8, 16, 16] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![32, 16, 32, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 8, 16, 16] (Function.update ![32, 16, 32, 32] (2 : I) 24) isoLeaf26_292 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 8, 16, 16] (2 : I) 24) ![32, 16, 32, 32] isoSub26_1_13
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 32, 32] : IV) (2 : I) 24 = ![32, 16, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_292_ok
  · have eq : Function.update (![24, 8, 16, 16] : IV) (2 : I) 24 = ![24, 8, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_1_13_ok

def isoSub26_1_15 : GridTree := .split 1 8 isoLeaf26_293 isoSub26_1_14
theorem isoSub26_1_15_ok : tree7 strictRay26 (1 : ℤ) ![24, 0, 16, 16] ![32, 16, 32, 32] isoSub26_1_15 := by
  change (![24, 0, 16, 16] : IV) (1 : I) ≤ 8 ∧ 8 ≤ (![32, 16, 32, 32] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 0, 16, 16] (Function.update ![32, 16, 32, 32] (1 : I) 8) isoLeaf26_293 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 0, 16, 16] (1 : I) 8) ![32, 16, 32, 32] isoSub26_1_14
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 32, 32] : IV) (1 : I) 8 = ![32, 8, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_293_ok
  · have eq : Function.update (![24, 0, 16, 16] : IV) (1 : I) 8 = ![24, 8, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_1_14_ok

def isoSub26_1_16 : GridTree := .split 0 24 isoLeaf26_294 isoSub26_1_15
theorem isoSub26_1_16_ok : tree7 strictRay26 (1 : ℤ) ![16, 0, 16, 16] ![32, 16, 32, 32] isoSub26_1_16 := by
  change (![16, 0, 16, 16] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 16, 32, 32] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 0, 16, 16] (Function.update ![32, 16, 32, 32] (0 : I) 24) isoLeaf26_294 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 0, 16, 16] (0 : I) 24) ![32, 16, 32, 32] isoSub26_1_15
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 32, 32] : IV) (0 : I) 24 = ![24, 16, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_294_ok
  · have eq : Function.update (![16, 0, 16, 16] : IV) (0 : I) 24 = ![24, 0, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_1_15_ok

def isoSub26_1_17 : GridTree := .split 3 16 isoLeaf26_295 isoSub26_1_16
theorem isoSub26_1_17_ok : tree7 strictRay26 (1 : ℤ) ![16, 0, 16, 0] ![32, 16, 32, 32] isoSub26_1_17 := by
  change (![16, 0, 16, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![32, 16, 32, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 0, 16, 0] (Function.update ![32, 16, 32, 32] (3 : I) 16) isoLeaf26_295 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 0, 16, 0] (3 : I) 16) ![32, 16, 32, 32] isoSub26_1_16
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 32, 32] : IV) (3 : I) 16 = ![32, 16, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_295_ok
  · have eq : Function.update (![16, 0, 16, 0] : IV) (3 : I) 16 = ![16, 0, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_1_16_ok

def isoSub26_1_18 : GridTree := .split 2 16 isoLeaf26_296 isoSub26_1_17
theorem isoSub26_1_18_ok : tree7 strictRay26 (1 : ℤ) ![16, 0, 0, 0] ![32, 16, 32, 32] isoSub26_1_18 := by
  change (![16, 0, 0, 0] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![32, 16, 32, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 0, 0, 0] (Function.update ![32, 16, 32, 32] (2 : I) 16) isoLeaf26_296 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 0, 0, 0] (2 : I) 16) ![32, 16, 32, 32] isoSub26_1_17
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 32, 32] : IV) (2 : I) 16 = ![32, 16, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_296_ok
  · have eq : Function.update (![16, 0, 0, 0] : IV) (2 : I) 16 = ![16, 0, 16, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_1_17_ok

end MathProofs.ConcaveCoverage.Box
