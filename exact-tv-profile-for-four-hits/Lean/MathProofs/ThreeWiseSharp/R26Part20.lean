import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_285 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_285_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 24, 32] ![26, 20, 28, 36] sharpLeaf26_285 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 16, 24, 32] ![26, 20, 28, 36] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_284 : GridTree := .leaf (some (6 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_284_ok : tree19 sharpRay26 (1 : ℤ) ![26, 16, 24, 32] ![28, 20, 28, 36] sharpLeaf26_284 := by
  change leaf19 sharpRay26 (1 : ℤ) ![26, 16, 24, 32] ![28, 20, 28, 36] (some (6 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_20_2 : GridTree := .split 0 26 sharpLeaf26_285 sharpLeaf26_284
theorem sharpSub26_20_2_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 24, 32] ![28, 20, 28, 36] sharpSub26_20_2 := by
  change (![24, 16, 24, 32] : IV) (0 : I) ≤ 26 ∧ 26 ≤ (![28, 20, 28, 36] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 24, 32] (Function.update ![28, 20, 28, 36] (0 : I) 26) sharpLeaf26_285 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 24, 32] (0 : I) 26) ![28, 20, 28, 36] sharpLeaf26_284
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 20, 28, 36] : IV) (0 : I) 26 = ![26, 20, 28, 36] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_285_ok
  · have eq : Function.update (![24, 16, 24, 32] : IV) (0 : I) 26 = ![26, 16, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_284_ok

def sharpLeaf26_283 : GridTree := .leaf (some (6 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_283_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 24, 36] ![28, 20, 28, 40] sharpLeaf26_283 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 16, 24, 36] ![28, 20, 28, 40] (some (6 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_20_4 : GridTree := .split 3 36 sharpSub26_20_2 sharpLeaf26_283
theorem sharpSub26_20_4_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 24, 32] ![28, 20, 28, 40] sharpSub26_20_4 := by
  change (![24, 16, 24, 32] : IV) (3 : I) ≤ 36 ∧ 36 ≤ (![28, 20, 28, 40] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 24, 32] (Function.update ![28, 20, 28, 40] (3 : I) 36) sharpSub26_20_2 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 24, 32] (3 : I) 36) ![28, 20, 28, 40] sharpLeaf26_283
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 20, 28, 40] : IV) (3 : I) 36 = ![28, 20, 28, 36] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_20_2_ok
  · have eq : Function.update (![24, 16, 24, 32] : IV) (3 : I) 36 = ![24, 16, 24, 36] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_283_ok

def sharpLeaf26_282 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_282_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 28, 32] ![28, 20, 32, 40] sharpLeaf26_282 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 16, 28, 32] ![28, 20, 32, 40] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_20_6 : GridTree := .split 2 28 sharpSub26_20_4 sharpLeaf26_282
theorem sharpSub26_20_6_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 24, 32] ![28, 20, 32, 40] sharpSub26_20_6 := by
  change (![24, 16, 24, 32] : IV) (2 : I) ≤ 28 ∧ 28 ≤ (![28, 20, 32, 40] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 24, 32] (Function.update ![28, 20, 32, 40] (2 : I) 28) sharpSub26_20_4 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 24, 32] (2 : I) 28) ![28, 20, 32, 40] sharpLeaf26_282
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 20, 32, 40] : IV) (2 : I) 28 = ![28, 20, 28, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_20_4_ok
  · have eq : Function.update (![24, 16, 24, 32] : IV) (2 : I) 28 = ![24, 16, 28, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_282_ok

def sharpLeaf26_281 : GridTree := .leaf (some (6 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_281_ok : tree19 sharpRay26 (1 : ℤ) ![24, 20, 24, 32] ![28, 24, 32, 40] sharpLeaf26_281 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 20, 24, 32] ![28, 24, 32, 40] (some (6 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_20_8 : GridTree := .split 1 20 sharpSub26_20_6 sharpLeaf26_281
theorem sharpSub26_20_8_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 24, 32] ![28, 24, 32, 40] sharpSub26_20_8 := by
  change (![24, 16, 24, 32] : IV) (1 : I) ≤ 20 ∧ 20 ≤ (![28, 24, 32, 40] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 24, 32] (Function.update ![28, 24, 32, 40] (1 : I) 20) sharpSub26_20_6 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 24, 32] (1 : I) 20) ![28, 24, 32, 40] sharpLeaf26_281
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 24, 32, 40] : IV) (1 : I) 20 = ![28, 20, 32, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_20_6_ok
  · have eq : Function.update (![24, 16, 24, 32] : IV) (1 : I) 20 = ![24, 20, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_281_ok

def sharpLeaf26_280 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_280_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 24, 32] ![32, 24, 32, 40] sharpLeaf26_280 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 16, 24, 32] ![32, 24, 32, 40] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_20_10 : GridTree := .split 0 28 sharpSub26_20_8 sharpLeaf26_280
theorem sharpSub26_20_10_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 24, 32] ![32, 24, 32, 40] sharpSub26_20_10 := by
  change (![24, 16, 24, 32] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 24, 32, 40] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 24, 32] (Function.update ![32, 24, 32, 40] (0 : I) 28) sharpSub26_20_8 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 24, 32] (0 : I) 28) ![32, 24, 32, 40] sharpLeaf26_280
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 32, 40] : IV) (0 : I) 28 = ![28, 24, 32, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_20_8_ok
  · have eq : Function.update (![24, 16, 24, 32] : IV) (0 : I) 28 = ![28, 16, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_280_ok

def sharpLeaf26_279 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_279_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 24, 40] ![32, 24, 32, 48] sharpLeaf26_279 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 16, 24, 40] ![32, 24, 32, 48] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_20_12 : GridTree := .split 3 40 sharpSub26_20_10 sharpLeaf26_279
theorem sharpSub26_20_12_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 24, 32] ![32, 24, 32, 48] sharpSub26_20_12 := by
  change (![24, 16, 24, 32] : IV) (3 : I) ≤ 40 ∧ 40 ≤ (![32, 24, 32, 48] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 24, 32] (Function.update ![32, 24, 32, 48] (3 : I) 40) sharpSub26_20_10 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 24, 32] (3 : I) 40) ![32, 24, 32, 48] sharpLeaf26_279
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 32, 48] : IV) (3 : I) 40 = ![32, 24, 32, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_20_10_ok
  · have eq : Function.update (![24, 16, 24, 32] : IV) (3 : I) 40 = ![24, 16, 24, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_279_ok

end MathProofs.ConcaveCoverage.Box
