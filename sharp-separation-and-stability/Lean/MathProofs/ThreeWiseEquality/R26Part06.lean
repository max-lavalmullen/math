import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_249 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_249_ok : tree7 strictRay26 (1 : ℤ) ![24, 24, 16, 16] ![28, 32, 24, 24] isoLeaf26_249 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 24, 16, 16] ![28, 32, 24, 24] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_248 : GridTree := .leaf (some (15 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_248_ok : tree7 strictRay26 (1 : ℤ) ![28, 24, 16, 16] ![32, 28, 24, 24] isoLeaf26_248 := by
  change leaf7 strictRay26 (1 : ℤ) ![28, 24, 16, 16] ![32, 28, 24, 24] (some (15 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_247 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_247_ok : tree7 strictRay26 (1 : ℤ) ![28, 28, 16, 16] ![32, 32, 20, 24] isoLeaf26_247 := by
  change leaf7 strictRay26 (1 : ℤ) ![28, 28, 16, 16] ![32, 32, 20, 24] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_246 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_246_ok : tree7 strictRay26 (1 : ℤ) ![28, 28, 20, 16] ![32, 32, 24, 24] isoLeaf26_246 := by
  change leaf7 strictRay26 (1 : ℤ) ![28, 28, 20, 16] ![32, 32, 24, 24] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_6_4 : GridTree := .split 2 20 isoLeaf26_247 isoLeaf26_246
theorem isoSub26_6_4_ok : tree7 strictRay26 (1 : ℤ) ![28, 28, 16, 16] ![32, 32, 24, 24] isoSub26_6_4 := by
  change (![28, 28, 16, 16] : IV) (2 : I) ≤ 20 ∧ 20 ≤ (![32, 32, 24, 24] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![28, 28, 16, 16] (Function.update ![32, 32, 24, 24] (2 : I) 20) isoLeaf26_247 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![28, 28, 16, 16] (2 : I) 20) ![32, 32, 24, 24] isoLeaf26_246
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 24, 24] : IV) (2 : I) 20 = ![32, 32, 20, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_247_ok
  · have eq : Function.update (![28, 28, 16, 16] : IV) (2 : I) 20 = ![28, 28, 20, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_246_ok

def isoSub26_6_5 : GridTree := .split 1 28 isoLeaf26_248 isoSub26_6_4
theorem isoSub26_6_5_ok : tree7 strictRay26 (1 : ℤ) ![28, 24, 16, 16] ![32, 32, 24, 24] isoSub26_6_5 := by
  change (![28, 24, 16, 16] : IV) (1 : I) ≤ 28 ∧ 28 ≤ (![32, 32, 24, 24] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![28, 24, 16, 16] (Function.update ![32, 32, 24, 24] (1 : I) 28) isoLeaf26_248 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![28, 24, 16, 16] (1 : I) 28) ![32, 32, 24, 24] isoSub26_6_4
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 24, 24] : IV) (1 : I) 28 = ![32, 28, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_248_ok
  · have eq : Function.update (![28, 24, 16, 16] : IV) (1 : I) 28 = ![28, 28, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_6_4_ok

def isoSub26_6_6 : GridTree := .split 0 28 isoLeaf26_249 isoSub26_6_5
theorem isoSub26_6_6_ok : tree7 strictRay26 (1 : ℤ) ![24, 24, 16, 16] ![32, 32, 24, 24] isoSub26_6_6 := by
  change (![24, 24, 16, 16] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 32, 24, 24] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 24, 16, 16] (Function.update ![32, 32, 24, 24] (0 : I) 28) isoLeaf26_249 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 24, 16, 16] (0 : I) 28) ![32, 32, 24, 24] isoSub26_6_5
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 24, 24] : IV) (0 : I) 28 = ![28, 32, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_249_ok
  · have eq : Function.update (![24, 24, 16, 16] : IV) (0 : I) 28 = ![28, 24, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_6_5_ok

def isoLeaf26_245 : GridTree := .leaf (some (15 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_245_ok : tree7 strictRay26 (1 : ℤ) ![24, 24, 16, 24] ![28, 28, 24, 32] isoLeaf26_245 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 24, 16, 24] ![28, 28, 24, 32] (some (15 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_244 : GridTree := .leaf (some (10 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_244_ok : tree7 strictRay26 (1 : ℤ) ![24, 28, 16, 24] ![28, 32, 20, 32] isoLeaf26_244 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 28, 16, 24] ![28, 32, 20, 32] (some (10 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_243 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_243_ok : tree7 strictRay26 (1 : ℤ) ![24, 28, 20, 24] ![28, 32, 24, 32] isoLeaf26_243 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 28, 20, 24] ![28, 32, 24, 32] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_6_10 : GridTree := .split 2 20 isoLeaf26_244 isoLeaf26_243
theorem isoSub26_6_10_ok : tree7 strictRay26 (1 : ℤ) ![24, 28, 16, 24] ![28, 32, 24, 32] isoSub26_6_10 := by
  change (![24, 28, 16, 24] : IV) (2 : I) ≤ 20 ∧ 20 ≤ (![28, 32, 24, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 28, 16, 24] (Function.update ![28, 32, 24, 32] (2 : I) 20) isoLeaf26_244 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 28, 16, 24] (2 : I) 20) ![28, 32, 24, 32] isoLeaf26_243
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 32, 24, 32] : IV) (2 : I) 20 = ![28, 32, 20, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_244_ok
  · have eq : Function.update (![24, 28, 16, 24] : IV) (2 : I) 20 = ![24, 28, 20, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_243_ok

def isoSub26_6_11 : GridTree := .split 1 28 isoLeaf26_245 isoSub26_6_10
theorem isoSub26_6_11_ok : tree7 strictRay26 (1 : ℤ) ![24, 24, 16, 24] ![28, 32, 24, 32] isoSub26_6_11 := by
  change (![24, 24, 16, 24] : IV) (1 : I) ≤ 28 ∧ 28 ≤ (![28, 32, 24, 32] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 24, 16, 24] (Function.update ![28, 32, 24, 32] (1 : I) 28) isoLeaf26_245 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 24, 16, 24] (1 : I) 28) ![28, 32, 24, 32] isoSub26_6_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 32, 24, 32] : IV) (1 : I) 28 = ![28, 28, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_245_ok
  · have eq : Function.update (![24, 24, 16, 24] : IV) (1 : I) 28 = ![24, 28, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_6_10_ok

def isoLeaf26_242 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_242_ok : tree7 strictRay26 (1 : ℤ) ![28, 24, 16, 24] ![32, 32, 24, 32] isoLeaf26_242 := by
  change leaf7 strictRay26 (1 : ℤ) ![28, 24, 16, 24] ![32, 32, 24, 32] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_6_13 : GridTree := .split 0 28 isoSub26_6_11 isoLeaf26_242
theorem isoSub26_6_13_ok : tree7 strictRay26 (1 : ℤ) ![24, 24, 16, 24] ![32, 32, 24, 32] isoSub26_6_13 := by
  change (![24, 24, 16, 24] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 32, 24, 32] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 24, 16, 24] (Function.update ![32, 32, 24, 32] (0 : I) 28) isoSub26_6_11 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 24, 16, 24] (0 : I) 28) ![32, 32, 24, 32] isoLeaf26_242
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 24, 32] : IV) (0 : I) 28 = ![28, 32, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_6_11_ok
  · have eq : Function.update (![24, 24, 16, 24] : IV) (0 : I) 28 = ![28, 24, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_242_ok

def isoSub26_6_14 : GridTree := .split 3 24 isoSub26_6_6 isoSub26_6_13
theorem isoSub26_6_14_ok : tree7 strictRay26 (1 : ℤ) ![24, 24, 16, 16] ![32, 32, 24, 32] isoSub26_6_14 := by
  change (![24, 24, 16, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 24, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 24, 16, 16] (Function.update ![32, 32, 24, 32] (3 : I) 24) isoSub26_6_6 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 24, 16, 16] (3 : I) 24) ![32, 32, 24, 32] isoSub26_6_13
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 24, 32] : IV) (3 : I) 24 = ![32, 32, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_6_6_ok
  · have eq : Function.update (![24, 24, 16, 16] : IV) (3 : I) 24 = ![24, 24, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_6_13_ok

def isoLeaf26_241 : GridTree := .leaf (some (15 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_241_ok : tree7 strictRay26 (1 : ℤ) ![24, 24, 24, 16] ![28, 28, 32, 24] isoLeaf26_241 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 24, 24, 16] ![28, 28, 32, 24] (some (15 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_240 : GridTree := .leaf (some (15 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_240_ok : tree7 strictRay26 (1 : ℤ) ![24, 28, 24, 16] ![28, 32, 28, 24] isoLeaf26_240 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 28, 24, 16] ![28, 32, 28, 24] (some (15 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_239 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_239_ok : tree7 strictRay26 (1 : ℤ) ![24, 28, 28, 16] ![28, 32, 32, 24] isoLeaf26_239 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 28, 28, 16] ![28, 32, 32, 24] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_6_18 : GridTree := .split 2 28 isoLeaf26_240 isoLeaf26_239
theorem isoSub26_6_18_ok : tree7 strictRay26 (1 : ℤ) ![24, 28, 24, 16] ![28, 32, 32, 24] isoSub26_6_18 := by
  change (![24, 28, 24, 16] : IV) (2 : I) ≤ 28 ∧ 28 ≤ (![28, 32, 32, 24] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 28, 24, 16] (Function.update ![28, 32, 32, 24] (2 : I) 28) isoLeaf26_240 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 28, 24, 16] (2 : I) 28) ![28, 32, 32, 24] isoLeaf26_239
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 32, 32, 24] : IV) (2 : I) 28 = ![28, 32, 28, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_240_ok
  · have eq : Function.update (![24, 28, 24, 16] : IV) (2 : I) 28 = ![24, 28, 28, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_239_ok

def isoSub26_6_19 : GridTree := .split 1 28 isoLeaf26_241 isoSub26_6_18
theorem isoSub26_6_19_ok : tree7 strictRay26 (1 : ℤ) ![24, 24, 24, 16] ![28, 32, 32, 24] isoSub26_6_19 := by
  change (![24, 24, 24, 16] : IV) (1 : I) ≤ 28 ∧ 28 ≤ (![28, 32, 32, 24] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 24, 24, 16] (Function.update ![28, 32, 32, 24] (1 : I) 28) isoLeaf26_241 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 24, 24, 16] (1 : I) 28) ![28, 32, 32, 24] isoSub26_6_18
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 32, 32, 24] : IV) (1 : I) 28 = ![28, 28, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_241_ok
  · have eq : Function.update (![24, 24, 24, 16] : IV) (1 : I) 28 = ![24, 28, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_6_18_ok

def isoLeaf26_238 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_238_ok : tree7 strictRay26 (1 : ℤ) ![28, 24, 24, 16] ![32, 32, 32, 24] isoLeaf26_238 := by
  change leaf7 strictRay26 (1 : ℤ) ![28, 24, 24, 16] ![32, 32, 32, 24] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_6_21 : GridTree := .split 0 28 isoSub26_6_19 isoLeaf26_238
theorem isoSub26_6_21_ok : tree7 strictRay26 (1 : ℤ) ![24, 24, 24, 16] ![32, 32, 32, 24] isoSub26_6_21 := by
  change (![24, 24, 24, 16] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 32, 32, 24] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 24, 24, 16] (Function.update ![32, 32, 32, 24] (0 : I) 28) isoSub26_6_19 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 24, 24, 16] (0 : I) 28) ![32, 32, 32, 24] isoLeaf26_238
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 24] : IV) (0 : I) 28 = ![28, 32, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_6_19_ok
  · have eq : Function.update (![24, 24, 24, 16] : IV) (0 : I) 28 = ![28, 24, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_238_ok

def isoLeaf26_237 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_237_ok : tree7 strictRay26 (1 : ℤ) ![24, 24, 24, 24] ![32, 32, 32, 32] isoLeaf26_237 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 24, 24, 24] ![32, 32, 32, 32] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_6_23 : GridTree := .split 3 24 isoSub26_6_21 isoLeaf26_237
theorem isoSub26_6_23_ok : tree7 strictRay26 (1 : ℤ) ![24, 24, 24, 16] ![32, 32, 32, 32] isoSub26_6_23 := by
  change (![24, 24, 24, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 32, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 24, 24, 16] (Function.update ![32, 32, 32, 32] (3 : I) 24) isoSub26_6_21 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 24, 24, 16] (3 : I) 24) ![32, 32, 32, 32] isoLeaf26_237
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 32] : IV) (3 : I) 24 = ![32, 32, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_6_21_ok
  · have eq : Function.update (![24, 24, 24, 16] : IV) (3 : I) 24 = ![24, 24, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_237_ok

def isoSub26_6_24 : GridTree := .split 2 24 isoSub26_6_14 isoSub26_6_23
theorem isoSub26_6_24_ok : tree7 strictRay26 (1 : ℤ) ![24, 24, 16, 16] ![32, 32, 32, 32] isoSub26_6_24 := by
  change (![24, 24, 16, 16] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 32, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 24, 16, 16] (Function.update ![32, 32, 32, 32] (2 : I) 24) isoSub26_6_14 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 24, 16, 16] (2 : I) 24) ![32, 32, 32, 32] isoSub26_6_23
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 32] : IV) (2 : I) 24 = ![32, 32, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_6_14_ok
  · have eq : Function.update (![24, 24, 16, 16] : IV) (2 : I) 24 = ![24, 24, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_6_23_ok

end MathProofs.ConcaveCoverage.Box
