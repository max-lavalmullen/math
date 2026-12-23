import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_262 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_262_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 16, 16] ![32, 24, 24, 24] isoLeaf26_262 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 16, 16, 16] ![32, 24, 24, 24] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_261 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_261_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 16, 24] ![28, 24, 24, 32] isoLeaf26_261 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 16, 16, 24] ![28, 24, 24, 32] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_260 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_260_ok : tree7 strictRay26 (1 : ℤ) ![28, 16, 16, 24] ![32, 20, 24, 32] isoLeaf26_260 := by
  change leaf7 strictRay26 (1 : ℤ) ![28, 16, 16, 24] ![32, 20, 24, 32] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_259 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_259_ok : tree7 strictRay26 (1 : ℤ) ![28, 20, 16, 24] ![32, 24, 20, 32] isoLeaf26_259 := by
  change leaf7 strictRay26 (1 : ℤ) ![28, 20, 16, 24] ![32, 24, 20, 32] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_258 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_258_ok : tree7 strictRay26 (1 : ℤ) ![28, 20, 20, 24] ![32, 24, 24, 32] isoLeaf26_258 := by
  change leaf7 strictRay26 (1 : ℤ) ![28, 20, 20, 24] ![32, 24, 24, 32] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_5_5 : GridTree := .split 2 20 isoLeaf26_259 isoLeaf26_258
theorem isoSub26_5_5_ok : tree7 strictRay26 (1 : ℤ) ![28, 20, 16, 24] ![32, 24, 24, 32] isoSub26_5_5 := by
  change (![28, 20, 16, 24] : IV) (2 : I) ≤ 20 ∧ 20 ≤ (![32, 24, 24, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![28, 20, 16, 24] (Function.update ![32, 24, 24, 32] (2 : I) 20) isoLeaf26_259 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![28, 20, 16, 24] (2 : I) 20) ![32, 24, 24, 32] isoLeaf26_258
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 24, 32] : IV) (2 : I) 20 = ![32, 24, 20, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_259_ok
  · have eq : Function.update (![28, 20, 16, 24] : IV) (2 : I) 20 = ![28, 20, 20, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_258_ok

def isoSub26_5_6 : GridTree := .split 1 20 isoLeaf26_260 isoSub26_5_5
theorem isoSub26_5_6_ok : tree7 strictRay26 (1 : ℤ) ![28, 16, 16, 24] ![32, 24, 24, 32] isoSub26_5_6 := by
  change (![28, 16, 16, 24] : IV) (1 : I) ≤ 20 ∧ 20 ≤ (![32, 24, 24, 32] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![28, 16, 16, 24] (Function.update ![32, 24, 24, 32] (1 : I) 20) isoLeaf26_260 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![28, 16, 16, 24] (1 : I) 20) ![32, 24, 24, 32] isoSub26_5_5
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 24, 32] : IV) (1 : I) 20 = ![32, 20, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_260_ok
  · have eq : Function.update (![28, 16, 16, 24] : IV) (1 : I) 20 = ![28, 20, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_5_5_ok

def isoSub26_5_7 : GridTree := .split 0 28 isoLeaf26_261 isoSub26_5_6
theorem isoSub26_5_7_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 16, 24] ![32, 24, 24, 32] isoSub26_5_7 := by
  change (![24, 16, 16, 24] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 24, 24, 32] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 16, 16, 24] (Function.update ![32, 24, 24, 32] (0 : I) 28) isoLeaf26_261 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 16, 16, 24] (0 : I) 28) ![32, 24, 24, 32] isoSub26_5_6
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 24, 32] : IV) (0 : I) 28 = ![28, 24, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_261_ok
  · have eq : Function.update (![24, 16, 16, 24] : IV) (0 : I) 28 = ![28, 16, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_5_6_ok

def isoSub26_5_8 : GridTree := .split 3 24 isoLeaf26_262 isoSub26_5_7
theorem isoSub26_5_8_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 16, 16] ![32, 24, 24, 32] isoSub26_5_8 := by
  change (![24, 16, 16, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![32, 24, 24, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 16, 16, 16] (Function.update ![32, 24, 24, 32] (3 : I) 24) isoLeaf26_262 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 16, 16, 16] (3 : I) 24) ![32, 24, 24, 32] isoSub26_5_7
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 24, 32] : IV) (3 : I) 24 = ![32, 24, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_262_ok
  · have eq : Function.update (![24, 16, 16, 16] : IV) (3 : I) 24 = ![24, 16, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_5_7_ok

def isoLeaf26_257 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_257_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 24, 16] ![28, 24, 32, 24] isoLeaf26_257 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 16, 24, 16] ![28, 24, 32, 24] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_256 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_256_ok : tree7 strictRay26 (1 : ℤ) ![28, 16, 24, 16] ![32, 20, 32, 24] isoLeaf26_256 := by
  change leaf7 strictRay26 (1 : ℤ) ![28, 16, 24, 16] ![32, 20, 32, 24] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_255 : GridTree := .leaf (some (15 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_255_ok : tree7 strictRay26 (1 : ℤ) ![28, 20, 24, 16] ![32, 24, 28, 24] isoLeaf26_255 := by
  change leaf7 strictRay26 (1 : ℤ) ![28, 20, 24, 16] ![32, 24, 28, 24] (some (15 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_254 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_254_ok : tree7 strictRay26 (1 : ℤ) ![28, 20, 28, 16] ![32, 24, 32, 24] isoLeaf26_254 := by
  change leaf7 strictRay26 (1 : ℤ) ![28, 20, 28, 16] ![32, 24, 32, 24] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_5_13 : GridTree := .split 2 28 isoLeaf26_255 isoLeaf26_254
theorem isoSub26_5_13_ok : tree7 strictRay26 (1 : ℤ) ![28, 20, 24, 16] ![32, 24, 32, 24] isoSub26_5_13 := by
  change (![28, 20, 24, 16] : IV) (2 : I) ≤ 28 ∧ 28 ≤ (![32, 24, 32, 24] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![28, 20, 24, 16] (Function.update ![32, 24, 32, 24] (2 : I) 28) isoLeaf26_255 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![28, 20, 24, 16] (2 : I) 28) ![32, 24, 32, 24] isoLeaf26_254
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 32, 24] : IV) (2 : I) 28 = ![32, 24, 28, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_255_ok
  · have eq : Function.update (![28, 20, 24, 16] : IV) (2 : I) 28 = ![28, 20, 28, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_254_ok

def isoSub26_5_14 : GridTree := .split 1 20 isoLeaf26_256 isoSub26_5_13
theorem isoSub26_5_14_ok : tree7 strictRay26 (1 : ℤ) ![28, 16, 24, 16] ![32, 24, 32, 24] isoSub26_5_14 := by
  change (![28, 16, 24, 16] : IV) (1 : I) ≤ 20 ∧ 20 ≤ (![32, 24, 32, 24] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![28, 16, 24, 16] (Function.update ![32, 24, 32, 24] (1 : I) 20) isoLeaf26_256 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![28, 16, 24, 16] (1 : I) 20) ![32, 24, 32, 24] isoSub26_5_13
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 32, 24] : IV) (1 : I) 20 = ![32, 20, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_256_ok
  · have eq : Function.update (![28, 16, 24, 16] : IV) (1 : I) 20 = ![28, 20, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_5_13_ok

def isoSub26_5_15 : GridTree := .split 0 28 isoLeaf26_257 isoSub26_5_14
theorem isoSub26_5_15_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 24, 16] ![32, 24, 32, 24] isoSub26_5_15 := by
  change (![24, 16, 24, 16] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 24, 32, 24] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 16, 24, 16] (Function.update ![32, 24, 32, 24] (0 : I) 28) isoLeaf26_257 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 16, 24, 16] (0 : I) 28) ![32, 24, 32, 24] isoSub26_5_14
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 32, 24] : IV) (0 : I) 28 = ![28, 24, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_257_ok
  · have eq : Function.update (![24, 16, 24, 16] : IV) (0 : I) 28 = ![28, 16, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_5_14_ok

def isoLeaf26_253 : GridTree := .leaf (some (12 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_253_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 24, 24] ![28, 20, 32, 32] isoLeaf26_253 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 16, 24, 24] ![28, 20, 32, 32] (some (12 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_252 : GridTree := .leaf (some (15 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_252_ok : tree7 strictRay26 (1 : ℤ) ![24, 20, 24, 24] ![28, 24, 28, 32] isoLeaf26_252 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 20, 24, 24] ![28, 24, 28, 32] (some (15 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_251 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_251_ok : tree7 strictRay26 (1 : ℤ) ![24, 20, 28, 24] ![28, 24, 32, 32] isoLeaf26_251 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 20, 28, 24] ![28, 24, 32, 32] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_5_19 : GridTree := .split 2 28 isoLeaf26_252 isoLeaf26_251
theorem isoSub26_5_19_ok : tree7 strictRay26 (1 : ℤ) ![24, 20, 24, 24] ![28, 24, 32, 32] isoSub26_5_19 := by
  change (![24, 20, 24, 24] : IV) (2 : I) ≤ 28 ∧ 28 ≤ (![28, 24, 32, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 20, 24, 24] (Function.update ![28, 24, 32, 32] (2 : I) 28) isoLeaf26_252 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 20, 24, 24] (2 : I) 28) ![28, 24, 32, 32] isoLeaf26_251
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 24, 32, 32] : IV) (2 : I) 28 = ![28, 24, 28, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_252_ok
  · have eq : Function.update (![24, 20, 24, 24] : IV) (2 : I) 28 = ![24, 20, 28, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_251_ok

def isoSub26_5_20 : GridTree := .split 1 20 isoLeaf26_253 isoSub26_5_19
theorem isoSub26_5_20_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 24, 24] ![28, 24, 32, 32] isoSub26_5_20 := by
  change (![24, 16, 24, 24] : IV) (1 : I) ≤ 20 ∧ 20 ≤ (![28, 24, 32, 32] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 16, 24, 24] (Function.update ![28, 24, 32, 32] (1 : I) 20) isoLeaf26_253 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 16, 24, 24] (1 : I) 20) ![28, 24, 32, 32] isoSub26_5_19
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 24, 32, 32] : IV) (1 : I) 20 = ![28, 20, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_253_ok
  · have eq : Function.update (![24, 16, 24, 24] : IV) (1 : I) 20 = ![24, 20, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_5_19_ok

def isoLeaf26_250 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_250_ok : tree7 strictRay26 (1 : ℤ) ![28, 16, 24, 24] ![32, 24, 32, 32] isoLeaf26_250 := by
  change leaf7 strictRay26 (1 : ℤ) ![28, 16, 24, 24] ![32, 24, 32, 32] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_5_22 : GridTree := .split 0 28 isoSub26_5_20 isoLeaf26_250
theorem isoSub26_5_22_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 24, 24] ![32, 24, 32, 32] isoSub26_5_22 := by
  change (![24, 16, 24, 24] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 24, 32, 32] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 16, 24, 24] (Function.update ![32, 24, 32, 32] (0 : I) 28) isoSub26_5_20 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 16, 24, 24] (0 : I) 28) ![32, 24, 32, 32] isoLeaf26_250
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 32, 32] : IV) (0 : I) 28 = ![28, 24, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_5_20_ok
  · have eq : Function.update (![24, 16, 24, 24] : IV) (0 : I) 28 = ![28, 16, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_250_ok

def isoSub26_5_23 : GridTree := .split 3 24 isoSub26_5_15 isoSub26_5_22
theorem isoSub26_5_23_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 24, 16] ![32, 24, 32, 32] isoSub26_5_23 := by
  change (![24, 16, 24, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![32, 24, 32, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 16, 24, 16] (Function.update ![32, 24, 32, 32] (3 : I) 24) isoSub26_5_15 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 16, 24, 16] (3 : I) 24) ![32, 24, 32, 32] isoSub26_5_22
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 32, 32] : IV) (3 : I) 24 = ![32, 24, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_5_15_ok
  · have eq : Function.update (![24, 16, 24, 16] : IV) (3 : I) 24 = ![24, 16, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_5_22_ok

def isoSub26_5_24 : GridTree := .split 2 24 isoSub26_5_8 isoSub26_5_23
theorem isoSub26_5_24_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 16, 16] ![32, 24, 32, 32] isoSub26_5_24 := by
  change (![24, 16, 16, 16] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![32, 24, 32, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 16, 16, 16] (Function.update ![32, 24, 32, 32] (2 : I) 24) isoSub26_5_8 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 16, 16, 16] (2 : I) 24) ![32, 24, 32, 32] isoSub26_5_23
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 32, 32] : IV) (2 : I) 24 = ![32, 24, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_5_8_ok
  · have eq : Function.update (![24, 16, 16, 16] : IV) (2 : I) 24 = ![24, 16, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_5_23_ok

end MathProofs.ConcaveCoverage.Box
