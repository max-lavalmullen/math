import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_249 : GridTree := .leaf (some (12 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_249_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 32, 16] ![24, 24, 40, 32] sharpLeaf26_249 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 16, 32, 16] ![24, 24, 40, 32] (some (12 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_248 : GridTree := .leaf (some (12 : M)) ![1, 1, 1, 0, 1, 1]
theorem sharpLeaf26_248_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 40, 16] ![24, 24, 48, 32] sharpLeaf26_248 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 16, 40, 16] ![24, 24, 48, 32] (some (12 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def sharpSub26_26_2 : GridTree := .split 2 40 sharpLeaf26_249 sharpLeaf26_248
theorem sharpSub26_26_2_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 32, 16] ![24, 24, 48, 32] sharpSub26_26_2 := by
  change (![16, 16, 32, 16] : IV) (2 : I) ≤ 40 ∧ 40 ≤ (![24, 24, 48, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 16, 32, 16] (Function.update ![24, 24, 48, 32] (2 : I) 40) sharpLeaf26_249 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 16, 32, 16] (2 : I) 40) ![24, 24, 48, 32] sharpLeaf26_248
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 24, 48, 32] : IV) (2 : I) 40 = ![24, 24, 40, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_249_ok
  · have eq : Function.update (![16, 16, 32, 16] : IV) (2 : I) 40 = ![16, 16, 40, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_248_ok

def sharpLeaf26_247 : GridTree := .leaf (some (9 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_247_ok : tree19 sharpRay26 (1 : ℤ) ![16, 24, 32, 16] ![24, 32, 40, 24] sharpLeaf26_247 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 24, 32, 16] ![24, 32, 40, 24] (some (9 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_246 : GridTree := .leaf (some (9 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_246_ok : tree19 sharpRay26 (1 : ℤ) ![16, 24, 32, 24] ![20, 32, 40, 32] sharpLeaf26_246 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 24, 32, 24] ![20, 32, 40, 32] (some (9 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_245 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_245_ok : tree19 sharpRay26 (1 : ℤ) ![20, 24, 32, 24] ![24, 32, 40, 32] sharpLeaf26_245 := by
  change leaf19 sharpRay26 (1 : ℤ) ![20, 24, 32, 24] ![24, 32, 40, 32] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_26_6 : GridTree := .split 0 20 sharpLeaf26_246 sharpLeaf26_245
theorem sharpSub26_26_6_ok : tree19 sharpRay26 (1 : ℤ) ![16, 24, 32, 24] ![24, 32, 40, 32] sharpSub26_26_6 := by
  change (![16, 24, 32, 24] : IV) (0 : I) ≤ 20 ∧ 20 ≤ (![24, 32, 40, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 24, 32, 24] (Function.update ![24, 32, 40, 32] (0 : I) 20) sharpLeaf26_246 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 24, 32, 24] (0 : I) 20) ![24, 32, 40, 32] sharpLeaf26_245
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 40, 32] : IV) (0 : I) 20 = ![20, 32, 40, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_246_ok
  · have eq : Function.update (![16, 24, 32, 24] : IV) (0 : I) 20 = ![20, 24, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_245_ok

def sharpSub26_26_7 : GridTree := .split 3 24 sharpLeaf26_247 sharpSub26_26_6
theorem sharpSub26_26_7_ok : tree19 sharpRay26 (1 : ℤ) ![16, 24, 32, 16] ![24, 32, 40, 32] sharpSub26_26_7 := by
  change (![16, 24, 32, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![24, 32, 40, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 24, 32, 16] (Function.update ![24, 32, 40, 32] (3 : I) 24) sharpLeaf26_247 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 24, 32, 16] (3 : I) 24) ![24, 32, 40, 32] sharpSub26_26_6
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 40, 32] : IV) (3 : I) 24 = ![24, 32, 40, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_247_ok
  · have eq : Function.update (![16, 24, 32, 16] : IV) (3 : I) 24 = ![16, 24, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_26_6_ok

def sharpLeaf26_244 : GridTree := .leaf (some (9 : M)) ![1, 1, 1, 0, 1, 1]
theorem sharpLeaf26_244_ok : tree19 sharpRay26 (1 : ℤ) ![16, 24, 40, 16] ![24, 32, 48, 24] sharpLeaf26_244 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 24, 40, 16] ![24, 32, 48, 24] (some (9 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def sharpLeaf26_243 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_243_ok : tree19 sharpRay26 (1 : ℤ) ![16, 24, 40, 24] ![24, 32, 48, 32] sharpLeaf26_243 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 24, 40, 24] ![24, 32, 48, 32] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_26_10 : GridTree := .split 3 24 sharpLeaf26_244 sharpLeaf26_243
theorem sharpSub26_26_10_ok : tree19 sharpRay26 (1 : ℤ) ![16, 24, 40, 16] ![24, 32, 48, 32] sharpSub26_26_10 := by
  change (![16, 24, 40, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![24, 32, 48, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 24, 40, 16] (Function.update ![24, 32, 48, 32] (3 : I) 24) sharpLeaf26_244 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 24, 40, 16] (3 : I) 24) ![24, 32, 48, 32] sharpLeaf26_243
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 48, 32] : IV) (3 : I) 24 = ![24, 32, 48, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_244_ok
  · have eq : Function.update (![16, 24, 40, 16] : IV) (3 : I) 24 = ![16, 24, 40, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_243_ok

def sharpSub26_26_11 : GridTree := .split 2 40 sharpSub26_26_7 sharpSub26_26_10
theorem sharpSub26_26_11_ok : tree19 sharpRay26 (1 : ℤ) ![16, 24, 32, 16] ![24, 32, 48, 32] sharpSub26_26_11 := by
  change (![16, 24, 32, 16] : IV) (2 : I) ≤ 40 ∧ 40 ≤ (![24, 32, 48, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 24, 32, 16] (Function.update ![24, 32, 48, 32] (2 : I) 40) sharpSub26_26_7 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 24, 32, 16] (2 : I) 40) ![24, 32, 48, 32] sharpSub26_26_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 48, 32] : IV) (2 : I) 40 = ![24, 32, 40, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_26_7_ok
  · have eq : Function.update (![16, 24, 32, 16] : IV) (2 : I) 40 = ![16, 24, 40, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_26_10_ok

def sharpSub26_26_12 : GridTree := .split 1 24 sharpSub26_26_2 sharpSub26_26_11
theorem sharpSub26_26_12_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 32, 16] ![24, 32, 48, 32] sharpSub26_26_12 := by
  change (![16, 16, 32, 16] : IV) (1 : I) ≤ 24 ∧ 24 ≤ (![24, 32, 48, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 16, 32, 16] (Function.update ![24, 32, 48, 32] (1 : I) 24) sharpSub26_26_2 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 16, 32, 16] (1 : I) 24) ![24, 32, 48, 32] sharpSub26_26_11
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 48, 32] : IV) (1 : I) 24 = ![24, 24, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_26_2_ok
  · have eq : Function.update (![16, 16, 32, 16] : IV) (1 : I) 24 = ![16, 24, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_26_11_ok

end MathProofs.ConcaveCoverage.Box
