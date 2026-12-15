import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_258 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_258_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 32, 0] ![24, 32, 48, 16] sharpLeaf26_258 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 16, 32, 0] ![24, 32, 48, 16] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_257 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_257_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 0] ![32, 24, 40, 8] sharpLeaf26_257 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 16, 32, 0] ![32, 24, 40, 8] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_256 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_256_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 8] ![28, 24, 40, 16] sharpLeaf26_256 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 16, 32, 8] ![28, 24, 40, 16] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_255 : GridTree := .leaf (some (5 : M)) ![1, 1, 1, 0, 1, 1]
theorem sharpLeaf26_255_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 32, 8] ![32, 24, 40, 16] sharpLeaf26_255 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 16, 32, 8] ![32, 24, 40, 16] (some (5 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def sharpSub26_25_4 : GridTree := .split 0 28 sharpLeaf26_256 sharpLeaf26_255
theorem sharpSub26_25_4_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 8] ![32, 24, 40, 16] sharpSub26_25_4 := by
  change (![24, 16, 32, 8] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 24, 40, 16] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 8] (Function.update ![32, 24, 40, 16] (0 : I) 28) sharpLeaf26_256 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 32, 8] (0 : I) 28) ![32, 24, 40, 16] sharpLeaf26_255
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 40, 16] : IV) (0 : I) 28 = ![28, 24, 40, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_256_ok
  · have eq : Function.update (![24, 16, 32, 8] : IV) (0 : I) 28 = ![28, 16, 32, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_255_ok

def sharpSub26_25_5 : GridTree := .split 3 8 sharpLeaf26_257 sharpSub26_25_4
theorem sharpSub26_25_5_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 0] ![32, 24, 40, 16] sharpSub26_25_5 := by
  change (![24, 16, 32, 0] : IV) (3 : I) ≤ 8 ∧ 8 ≤ (![32, 24, 40, 16] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 0] (Function.update ![32, 24, 40, 16] (3 : I) 8) sharpLeaf26_257 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 32, 0] (3 : I) 8) ![32, 24, 40, 16] sharpSub26_25_4
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 40, 16] : IV) (3 : I) 8 = ![32, 24, 40, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_257_ok
  · have eq : Function.update (![24, 16, 32, 0] : IV) (3 : I) 8 = ![24, 16, 32, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_25_4_ok

def sharpLeaf26_254 : GridTree := .leaf (some (3 : M)) ![1, 1, 1, 0, 1, 1]
theorem sharpLeaf26_254_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 40, 0] ![32, 24, 48, 16] sharpLeaf26_254 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 16, 40, 0] ![32, 24, 48, 16] (some (3 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def sharpSub26_25_7 : GridTree := .split 2 40 sharpSub26_25_5 sharpLeaf26_254
theorem sharpSub26_25_7_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 0] ![32, 24, 48, 16] sharpSub26_25_7 := by
  change (![24, 16, 32, 0] : IV) (2 : I) ≤ 40 ∧ 40 ≤ (![32, 24, 48, 16] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 0] (Function.update ![32, 24, 48, 16] (2 : I) 40) sharpSub26_25_5 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 32, 0] (2 : I) 40) ![32, 24, 48, 16] sharpLeaf26_254
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 48, 16] : IV) (2 : I) 40 = ![32, 24, 40, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_25_5_ok
  · have eq : Function.update (![24, 16, 32, 0] : IV) (2 : I) 40 = ![24, 16, 40, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_254_ok

def sharpLeaf26_253 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_253_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 32, 0] ![32, 32, 40, 8] sharpLeaf26_253 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 24, 32, 0] ![32, 32, 40, 8] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_252 : GridTree := .leaf (some (9 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_252_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 32, 8] ![28, 32, 40, 16] sharpLeaf26_252 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 24, 32, 8] ![28, 32, 40, 16] (some (9 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_251 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_251_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 32, 8] ![32, 32, 40, 16] sharpLeaf26_251 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 24, 32, 8] ![32, 32, 40, 16] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_25_11 : GridTree := .split 0 28 sharpLeaf26_252 sharpLeaf26_251
theorem sharpSub26_25_11_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 32, 8] ![32, 32, 40, 16] sharpSub26_25_11 := by
  change (![24, 24, 32, 8] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 32, 40, 16] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 32, 8] (Function.update ![32, 32, 40, 16] (0 : I) 28) sharpLeaf26_252 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 32, 8] (0 : I) 28) ![32, 32, 40, 16] sharpLeaf26_251
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 40, 16] : IV) (0 : I) 28 = ![28, 32, 40, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_252_ok
  · have eq : Function.update (![24, 24, 32, 8] : IV) (0 : I) 28 = ![28, 24, 32, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_251_ok

def sharpSub26_25_12 : GridTree := .split 3 8 sharpLeaf26_253 sharpSub26_25_11
theorem sharpSub26_25_12_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 32, 0] ![32, 32, 40, 16] sharpSub26_25_12 := by
  change (![24, 24, 32, 0] : IV) (3 : I) ≤ 8 ∧ 8 ≤ (![32, 32, 40, 16] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 32, 0] (Function.update ![32, 32, 40, 16] (3 : I) 8) sharpLeaf26_253 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 32, 0] (3 : I) 8) ![32, 32, 40, 16] sharpSub26_25_11
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 40, 16] : IV) (3 : I) 8 = ![32, 32, 40, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_253_ok
  · have eq : Function.update (![24, 24, 32, 0] : IV) (3 : I) 8 = ![24, 24, 32, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_25_11_ok

def sharpLeaf26_250 : GridTree := .leaf (some (3 : M)) ![1, 1, 1, 0, 1, 1]
theorem sharpLeaf26_250_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 40, 0] ![32, 32, 48, 16] sharpLeaf26_250 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 24, 40, 0] ![32, 32, 48, 16] (some (3 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def sharpSub26_25_14 : GridTree := .split 2 40 sharpSub26_25_12 sharpLeaf26_250
theorem sharpSub26_25_14_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 32, 0] ![32, 32, 48, 16] sharpSub26_25_14 := by
  change (![24, 24, 32, 0] : IV) (2 : I) ≤ 40 ∧ 40 ≤ (![32, 32, 48, 16] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 32, 0] (Function.update ![32, 32, 48, 16] (2 : I) 40) sharpSub26_25_12 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 32, 0] (2 : I) 40) ![32, 32, 48, 16] sharpLeaf26_250
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 48, 16] : IV) (2 : I) 40 = ![32, 32, 40, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_25_12_ok
  · have eq : Function.update (![24, 24, 32, 0] : IV) (2 : I) 40 = ![24, 24, 40, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_250_ok

def sharpSub26_25_15 : GridTree := .split 1 24 sharpSub26_25_7 sharpSub26_25_14
theorem sharpSub26_25_15_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 0] ![32, 32, 48, 16] sharpSub26_25_15 := by
  change (![24, 16, 32, 0] : IV) (1 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 48, 16] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 0] (Function.update ![32, 32, 48, 16] (1 : I) 24) sharpSub26_25_7 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 32, 0] (1 : I) 24) ![32, 32, 48, 16] sharpSub26_25_14
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 48, 16] : IV) (1 : I) 24 = ![32, 24, 48, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_25_7_ok
  · have eq : Function.update (![24, 16, 32, 0] : IV) (1 : I) 24 = ![24, 24, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_25_14_ok

def sharpSub26_25_16 : GridTree := .split 0 24 sharpLeaf26_258 sharpSub26_25_15
theorem sharpSub26_25_16_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 32, 0] ![32, 32, 48, 16] sharpSub26_25_16 := by
  change (![16, 16, 32, 0] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 48, 16] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 16, 32, 0] (Function.update ![32, 32, 48, 16] (0 : I) 24) sharpLeaf26_258 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 16, 32, 0] (0 : I) 24) ![32, 32, 48, 16] sharpSub26_25_15
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 48, 16] : IV) (0 : I) 24 = ![24, 32, 48, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_258_ok
  · have eq : Function.update (![16, 16, 32, 0] : IV) (0 : I) 24 = ![24, 16, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_25_15_ok

end MathProofs.ConcaveCoverage.Box
