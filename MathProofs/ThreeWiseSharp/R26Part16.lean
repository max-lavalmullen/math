import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_323 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_323_ok : tree19 sharpRay26 (1 : ℤ) ![16, 0, 0, 32] ![32, 16, 16, 48] sharpLeaf26_323 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 0, 0, 32] ![32, 16, 16, 48] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_322 : GridTree := .leaf (some (3 : M)) ![1, 1, 1, 1, 0, 1]
theorem sharpLeaf26_322_ok : tree19 sharpRay26 (1 : ℤ) ![16, 0, 0, 48] ![32, 16, 16, 64] sharpLeaf26_322 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 0, 0, 48] ![32, 16, 16, 64] (some (3 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def sharpSub26_16_2 : GridTree := .split 3 48 sharpLeaf26_323 sharpLeaf26_322
theorem sharpSub26_16_2_ok : tree19 sharpRay26 (1 : ℤ) ![16, 0, 0, 32] ![32, 16, 16, 64] sharpSub26_16_2 := by
  change (![16, 0, 0, 32] : IV) (3 : I) ≤ 48 ∧ 48 ≤ (![32, 16, 16, 64] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 0, 0, 32] (Function.update ![32, 16, 16, 64] (3 : I) 48) sharpLeaf26_323 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 0, 0, 32] (3 : I) 48) ![32, 16, 16, 64] sharpLeaf26_322
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 16, 64] : IV) (3 : I) 48 = ![32, 16, 16, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_323_ok
  · have eq : Function.update (![16, 0, 0, 32] : IV) (3 : I) 48 = ![16, 0, 0, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_322_ok

def sharpLeaf26_321 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_321_ok : tree19 sharpRay26 (1 : ℤ) ![16, 0, 16, 32] ![24, 16, 32, 48] sharpLeaf26_321 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 0, 16, 32] ![24, 16, 32, 48] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_320 : GridTree := .leaf (some (5 : M)) ![1, 1, 1, 1, 0, 1]
theorem sharpLeaf26_320_ok : tree19 sharpRay26 (1 : ℤ) ![24, 0, 16, 32] ![32, 8, 32, 48] sharpLeaf26_320 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 0, 16, 32] ![32, 8, 32, 48] (some (5 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def sharpLeaf26_319 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_319_ok : tree19 sharpRay26 (1 : ℤ) ![24, 8, 16, 32] ![28, 16, 24, 40] sharpLeaf26_319 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 8, 16, 32] ![28, 16, 24, 40] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_318 : GridTree := .leaf (some (6 : M)) ![1, 1, 1, 1, 0, 1]
theorem sharpLeaf26_318_ok : tree19 sharpRay26 (1 : ℤ) ![28, 8, 16, 32] ![32, 16, 24, 40] sharpLeaf26_318 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 8, 16, 32] ![32, 16, 24, 40] (some (6 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def sharpSub26_16_7 : GridTree := .split 0 28 sharpLeaf26_319 sharpLeaf26_318
theorem sharpSub26_16_7_ok : tree19 sharpRay26 (1 : ℤ) ![24, 8, 16, 32] ![32, 16, 24, 40] sharpSub26_16_7 := by
  change (![24, 8, 16, 32] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 16, 24, 40] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 8, 16, 32] (Function.update ![32, 16, 24, 40] (0 : I) 28) sharpLeaf26_319 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 8, 16, 32] (0 : I) 28) ![32, 16, 24, 40] sharpLeaf26_318
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 24, 40] : IV) (0 : I) 28 = ![28, 16, 24, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_319_ok
  · have eq : Function.update (![24, 8, 16, 32] : IV) (0 : I) 28 = ![28, 8, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_318_ok

def sharpLeaf26_317 : GridTree := .leaf (some (5 : M)) ![1, 1, 1, 1, 0, 1]
theorem sharpLeaf26_317_ok : tree19 sharpRay26 (1 : ℤ) ![24, 8, 16, 40] ![32, 16, 24, 48] sharpLeaf26_317 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 8, 16, 40] ![32, 16, 24, 48] (some (5 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def sharpSub26_16_9 : GridTree := .split 3 40 sharpSub26_16_7 sharpLeaf26_317
theorem sharpSub26_16_9_ok : tree19 sharpRay26 (1 : ℤ) ![24, 8, 16, 32] ![32, 16, 24, 48] sharpSub26_16_9 := by
  change (![24, 8, 16, 32] : IV) (3 : I) ≤ 40 ∧ 40 ≤ (![32, 16, 24, 48] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 8, 16, 32] (Function.update ![32, 16, 24, 48] (3 : I) 40) sharpSub26_16_7 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 8, 16, 32] (3 : I) 40) ![32, 16, 24, 48] sharpLeaf26_317
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 24, 48] : IV) (3 : I) 40 = ![32, 16, 24, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_16_7_ok
  · have eq : Function.update (![24, 8, 16, 32] : IV) (3 : I) 40 = ![24, 8, 16, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_317_ok

def sharpLeaf26_316 : GridTree := .leaf (some (12 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_316_ok : tree19 sharpRay26 (1 : ℤ) ![24, 8, 24, 32] ![28, 16, 32, 40] sharpLeaf26_316 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 8, 24, 32] ![28, 16, 32, 40] (some (12 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_315 : GridTree := .leaf (some (6 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_315_ok : tree19 sharpRay26 (1 : ℤ) ![28, 8, 24, 32] ![32, 16, 32, 40] sharpLeaf26_315 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 8, 24, 32] ![32, 16, 32, 40] (some (6 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_16_12 : GridTree := .split 0 28 sharpLeaf26_316 sharpLeaf26_315
theorem sharpSub26_16_12_ok : tree19 sharpRay26 (1 : ℤ) ![24, 8, 24, 32] ![32, 16, 32, 40] sharpSub26_16_12 := by
  change (![24, 8, 24, 32] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 16, 32, 40] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 8, 24, 32] (Function.update ![32, 16, 32, 40] (0 : I) 28) sharpLeaf26_316 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 8, 24, 32] (0 : I) 28) ![32, 16, 32, 40] sharpLeaf26_315
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 32, 40] : IV) (0 : I) 28 = ![28, 16, 32, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_316_ok
  · have eq : Function.update (![24, 8, 24, 32] : IV) (0 : I) 28 = ![28, 8, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_315_ok

def sharpLeaf26_314 : GridTree := .leaf (some (5 : M)) ![1, 1, 1, 1, 0, 1]
theorem sharpLeaf26_314_ok : tree19 sharpRay26 (1 : ℤ) ![24, 8, 24, 40] ![32, 16, 32, 48] sharpLeaf26_314 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 8, 24, 40] ![32, 16, 32, 48] (some (5 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def sharpSub26_16_14 : GridTree := .split 3 40 sharpSub26_16_12 sharpLeaf26_314
theorem sharpSub26_16_14_ok : tree19 sharpRay26 (1 : ℤ) ![24, 8, 24, 32] ![32, 16, 32, 48] sharpSub26_16_14 := by
  change (![24, 8, 24, 32] : IV) (3 : I) ≤ 40 ∧ 40 ≤ (![32, 16, 32, 48] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 8, 24, 32] (Function.update ![32, 16, 32, 48] (3 : I) 40) sharpSub26_16_12 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 8, 24, 32] (3 : I) 40) ![32, 16, 32, 48] sharpLeaf26_314
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 32, 48] : IV) (3 : I) 40 = ![32, 16, 32, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_16_12_ok
  · have eq : Function.update (![24, 8, 24, 32] : IV) (3 : I) 40 = ![24, 8, 24, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_314_ok

def sharpSub26_16_15 : GridTree := .split 2 24 sharpSub26_16_9 sharpSub26_16_14
theorem sharpSub26_16_15_ok : tree19 sharpRay26 (1 : ℤ) ![24, 8, 16, 32] ![32, 16, 32, 48] sharpSub26_16_15 := by
  change (![24, 8, 16, 32] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![32, 16, 32, 48] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 8, 16, 32] (Function.update ![32, 16, 32, 48] (2 : I) 24) sharpSub26_16_9 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 8, 16, 32] (2 : I) 24) ![32, 16, 32, 48] sharpSub26_16_14
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 32, 48] : IV) (2 : I) 24 = ![32, 16, 24, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_16_9_ok
  · have eq : Function.update (![24, 8, 16, 32] : IV) (2 : I) 24 = ![24, 8, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_16_14_ok

def sharpSub26_16_16 : GridTree := .split 1 8 sharpLeaf26_320 sharpSub26_16_15
theorem sharpSub26_16_16_ok : tree19 sharpRay26 (1 : ℤ) ![24, 0, 16, 32] ![32, 16, 32, 48] sharpSub26_16_16 := by
  change (![24, 0, 16, 32] : IV) (1 : I) ≤ 8 ∧ 8 ≤ (![32, 16, 32, 48] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 0, 16, 32] (Function.update ![32, 16, 32, 48] (1 : I) 8) sharpLeaf26_320 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 0, 16, 32] (1 : I) 8) ![32, 16, 32, 48] sharpSub26_16_15
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 32, 48] : IV) (1 : I) 8 = ![32, 8, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_320_ok
  · have eq : Function.update (![24, 0, 16, 32] : IV) (1 : I) 8 = ![24, 8, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_16_15_ok

def sharpSub26_16_17 : GridTree := .split 0 24 sharpLeaf26_321 sharpSub26_16_16
theorem sharpSub26_16_17_ok : tree19 sharpRay26 (1 : ℤ) ![16, 0, 16, 32] ![32, 16, 32, 48] sharpSub26_16_17 := by
  change (![16, 0, 16, 32] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 16, 32, 48] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 0, 16, 32] (Function.update ![32, 16, 32, 48] (0 : I) 24) sharpLeaf26_321 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 0, 16, 32] (0 : I) 24) ![32, 16, 32, 48] sharpSub26_16_16
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 32, 48] : IV) (0 : I) 24 = ![24, 16, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_321_ok
  · have eq : Function.update (![16, 0, 16, 32] : IV) (0 : I) 24 = ![24, 0, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_16_16_ok

def sharpLeaf26_313 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 1, 0, 1]
theorem sharpLeaf26_313_ok : tree19 sharpRay26 (1 : ℤ) ![16, 0, 16, 48] ![32, 16, 32, 64] sharpLeaf26_313 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 0, 16, 48] ![32, 16, 32, 64] (some (0 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def sharpSub26_16_19 : GridTree := .split 3 48 sharpSub26_16_17 sharpLeaf26_313
theorem sharpSub26_16_19_ok : tree19 sharpRay26 (1 : ℤ) ![16, 0, 16, 32] ![32, 16, 32, 64] sharpSub26_16_19 := by
  change (![16, 0, 16, 32] : IV) (3 : I) ≤ 48 ∧ 48 ≤ (![32, 16, 32, 64] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 0, 16, 32] (Function.update ![32, 16, 32, 64] (3 : I) 48) sharpSub26_16_17 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 0, 16, 32] (3 : I) 48) ![32, 16, 32, 64] sharpLeaf26_313
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 32, 64] : IV) (3 : I) 48 = ![32, 16, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_16_17_ok
  · have eq : Function.update (![16, 0, 16, 32] : IV) (3 : I) 48 = ![16, 0, 16, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_313_ok

def sharpSub26_16_20 : GridTree := .split 2 16 sharpSub26_16_2 sharpSub26_16_19
theorem sharpSub26_16_20_ok : tree19 sharpRay26 (1 : ℤ) ![16, 0, 0, 32] ![32, 16, 32, 64] sharpSub26_16_20 := by
  change (![16, 0, 0, 32] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![32, 16, 32, 64] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 0, 0, 32] (Function.update ![32, 16, 32, 64] (2 : I) 16) sharpSub26_16_2 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 0, 0, 32] (2 : I) 16) ![32, 16, 32, 64] sharpSub26_16_19
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 32, 64] : IV) (2 : I) 16 = ![32, 16, 16, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_16_2_ok
  · have eq : Function.update (![16, 0, 0, 32] : IV) (2 : I) 16 = ![16, 0, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_16_19_ok

end MathProofs.ConcaveCoverage.Box
