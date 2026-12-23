import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_277 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_277_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 16, 0] ![24, 32, 32, 16] isoLeaf26_277 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 16, 16, 0] ![24, 32, 32, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_276 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_276_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 16, 0] ![32, 24, 32, 16] isoLeaf26_276 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 16, 16, 0] ![32, 24, 32, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_275 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_275_ok : tree7 strictRay26 (1 : ℤ) ![24, 24, 16, 0] ![32, 32, 24, 16] isoLeaf26_275 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 24, 16, 0] ![32, 32, 24, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_274 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_274_ok : tree7 strictRay26 (1 : ℤ) ![24, 24, 24, 0] ![32, 32, 32, 8] isoLeaf26_274 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 24, 24, 0] ![32, 32, 32, 8] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_273 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_273_ok : tree7 strictRay26 (1 : ℤ) ![24, 24, 24, 8] ![28, 32, 32, 16] isoLeaf26_273 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 24, 24, 8] ![28, 32, 32, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_272 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_272_ok : tree7 strictRay26 (1 : ℤ) ![28, 24, 24, 8] ![32, 28, 32, 16] isoLeaf26_272 := by
  change leaf7 strictRay26 (1 : ℤ) ![28, 24, 24, 8] ![32, 28, 32, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_271 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_271_ok : tree7 strictRay26 (1 : ℤ) ![28, 28, 24, 8] ![32, 32, 28, 16] isoLeaf26_271 := by
  change leaf7 strictRay26 (1 : ℤ) ![28, 28, 24, 8] ![32, 32, 28, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_270 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_270_ok : tree7 strictRay26 (1 : ℤ) ![28, 28, 28, 8] ![32, 32, 32, 16] isoLeaf26_270 := by
  change leaf7 strictRay26 (1 : ℤ) ![28, 28, 28, 8] ![32, 32, 32, 16] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_3_8 : GridTree := .split 2 28 isoLeaf26_271 isoLeaf26_270
theorem isoSub26_3_8_ok : tree7 strictRay26 (1 : ℤ) ![28, 28, 24, 8] ![32, 32, 32, 16] isoSub26_3_8 := by
  change (![28, 28, 24, 8] : IV) (2 : I) ≤ 28 ∧ 28 ≤ (![32, 32, 32, 16] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![28, 28, 24, 8] (Function.update ![32, 32, 32, 16] (2 : I) 28) isoLeaf26_271 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![28, 28, 24, 8] (2 : I) 28) ![32, 32, 32, 16] isoLeaf26_270
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 16] : IV) (2 : I) 28 = ![32, 32, 28, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_271_ok
  · have eq : Function.update (![28, 28, 24, 8] : IV) (2 : I) 28 = ![28, 28, 28, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_270_ok

def isoSub26_3_9 : GridTree := .split 1 28 isoLeaf26_272 isoSub26_3_8
theorem isoSub26_3_9_ok : tree7 strictRay26 (1 : ℤ) ![28, 24, 24, 8] ![32, 32, 32, 16] isoSub26_3_9 := by
  change (![28, 24, 24, 8] : IV) (1 : I) ≤ 28 ∧ 28 ≤ (![32, 32, 32, 16] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![28, 24, 24, 8] (Function.update ![32, 32, 32, 16] (1 : I) 28) isoLeaf26_272 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![28, 24, 24, 8] (1 : I) 28) ![32, 32, 32, 16] isoSub26_3_8
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 16] : IV) (1 : I) 28 = ![32, 28, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_272_ok
  · have eq : Function.update (![28, 24, 24, 8] : IV) (1 : I) 28 = ![28, 28, 24, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_3_8_ok

def isoSub26_3_10 : GridTree := .split 0 28 isoLeaf26_273 isoSub26_3_9
theorem isoSub26_3_10_ok : tree7 strictRay26 (1 : ℤ) ![24, 24, 24, 8] ![32, 32, 32, 16] isoSub26_3_10 := by
  change (![24, 24, 24, 8] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 32, 32, 16] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 24, 24, 8] (Function.update ![32, 32, 32, 16] (0 : I) 28) isoLeaf26_273 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 24, 24, 8] (0 : I) 28) ![32, 32, 32, 16] isoSub26_3_9
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 16] : IV) (0 : I) 28 = ![28, 32, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_273_ok
  · have eq : Function.update (![24, 24, 24, 8] : IV) (0 : I) 28 = ![28, 24, 24, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_3_9_ok

def isoSub26_3_11 : GridTree := .split 3 8 isoLeaf26_274 isoSub26_3_10
theorem isoSub26_3_11_ok : tree7 strictRay26 (1 : ℤ) ![24, 24, 24, 0] ![32, 32, 32, 16] isoSub26_3_11 := by
  change (![24, 24, 24, 0] : IV) (3 : I) ≤ 8 ∧ 8 ≤ (![32, 32, 32, 16] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 24, 24, 0] (Function.update ![32, 32, 32, 16] (3 : I) 8) isoLeaf26_274 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 24, 24, 0] (3 : I) 8) ![32, 32, 32, 16] isoSub26_3_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 16] : IV) (3 : I) 8 = ![32, 32, 32, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_274_ok
  · have eq : Function.update (![24, 24, 24, 0] : IV) (3 : I) 8 = ![24, 24, 24, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_3_10_ok

def isoSub26_3_12 : GridTree := .split 2 24 isoLeaf26_275 isoSub26_3_11
theorem isoSub26_3_12_ok : tree7 strictRay26 (1 : ℤ) ![24, 24, 16, 0] ![32, 32, 32, 16] isoSub26_3_12 := by
  change (![24, 24, 16, 0] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 32, 16] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 24, 16, 0] (Function.update ![32, 32, 32, 16] (2 : I) 24) isoLeaf26_275 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 24, 16, 0] (2 : I) 24) ![32, 32, 32, 16] isoSub26_3_11
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 16] : IV) (2 : I) 24 = ![32, 32, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_275_ok
  · have eq : Function.update (![24, 24, 16, 0] : IV) (2 : I) 24 = ![24, 24, 24, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_3_11_ok

def isoSub26_3_13 : GridTree := .split 1 24 isoLeaf26_276 isoSub26_3_12
theorem isoSub26_3_13_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 16, 0] ![32, 32, 32, 16] isoSub26_3_13 := by
  change (![24, 16, 16, 0] : IV) (1 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 32, 16] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 16, 16, 0] (Function.update ![32, 32, 32, 16] (1 : I) 24) isoLeaf26_276 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 16, 16, 0] (1 : I) 24) ![32, 32, 32, 16] isoSub26_3_12
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 16] : IV) (1 : I) 24 = ![32, 24, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_276_ok
  · have eq : Function.update (![24, 16, 16, 0] : IV) (1 : I) 24 = ![24, 24, 16, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_3_12_ok

def isoSub26_3_14 : GridTree := .split 0 24 isoLeaf26_277 isoSub26_3_13
theorem isoSub26_3_14_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 16, 0] ![32, 32, 32, 16] isoSub26_3_14 := by
  change (![16, 16, 16, 0] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 32, 16] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 16, 16, 0] (Function.update ![32, 32, 32, 16] (0 : I) 24) isoLeaf26_277 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 16, 16, 0] (0 : I) 24) ![32, 32, 32, 16] isoSub26_3_13
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 16] : IV) (0 : I) 24 = ![24, 32, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_277_ok
  · have eq : Function.update (![16, 16, 16, 0] : IV) (0 : I) 24 = ![24, 16, 16, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_3_13_ok

end MathProofs.ConcaveCoverage.Box
