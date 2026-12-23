import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_371 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_371_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 16] ![28, 32, 24, 24] sharpLeaf26_371 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 24, 16, 16] ![28, 32, 24, 24] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_370 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_370_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 16, 16] ![32, 28, 20, 24] sharpLeaf26_370 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 24, 16, 16] ![32, 28, 20, 24] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_369 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_369_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 20, 16] ![32, 28, 24, 20] sharpLeaf26_369 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 24, 20, 16] ![32, 28, 24, 20] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_368 : GridTree := .leaf (some (15 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_368_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 20, 20] ![30, 28, 24, 24] sharpLeaf26_368 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 24, 20, 20] ![30, 28, 24, 24] (some (15 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_367 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_367_ok : tree19 sharpRay26 (1 : ℤ) ![30, 24, 20, 20] ![32, 28, 24, 24] sharpLeaf26_367 := by
  change leaf19 sharpRay26 (1 : ℤ) ![30, 24, 20, 20] ![32, 28, 24, 24] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_9_5 : GridTree := .split 0 30 sharpLeaf26_368 sharpLeaf26_367
theorem sharpSub26_9_5_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 20, 20] ![32, 28, 24, 24] sharpSub26_9_5 := by
  change (![28, 24, 20, 20] : IV) (0 : I) ≤ 30 ∧ 30 ≤ (![32, 28, 24, 24] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 24, 20, 20] (Function.update ![32, 28, 24, 24] (0 : I) 30) sharpLeaf26_368 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 24, 20, 20] (0 : I) 30) ![32, 28, 24, 24] sharpLeaf26_367
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 28, 24, 24] : IV) (0 : I) 30 = ![30, 28, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_368_ok
  · have eq : Function.update (![28, 24, 20, 20] : IV) (0 : I) 30 = ![30, 24, 20, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_367_ok

def sharpSub26_9_6 : GridTree := .split 3 20 sharpLeaf26_369 sharpSub26_9_5
theorem sharpSub26_9_6_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 20, 16] ![32, 28, 24, 24] sharpSub26_9_6 := by
  change (![28, 24, 20, 16] : IV) (3 : I) ≤ 20 ∧ 20 ≤ (![32, 28, 24, 24] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 24, 20, 16] (Function.update ![32, 28, 24, 24] (3 : I) 20) sharpLeaf26_369 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 24, 20, 16] (3 : I) 20) ![32, 28, 24, 24] sharpSub26_9_5
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 28, 24, 24] : IV) (3 : I) 20 = ![32, 28, 24, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_369_ok
  · have eq : Function.update (![28, 24, 20, 16] : IV) (3 : I) 20 = ![28, 24, 20, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_9_5_ok

def sharpSub26_9_7 : GridTree := .split 2 20 sharpLeaf26_370 sharpSub26_9_6
theorem sharpSub26_9_7_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 16, 16] ![32, 28, 24, 24] sharpSub26_9_7 := by
  change (![28, 24, 16, 16] : IV) (2 : I) ≤ 20 ∧ 20 ≤ (![32, 28, 24, 24] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 24, 16, 16] (Function.update ![32, 28, 24, 24] (2 : I) 20) sharpLeaf26_370 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 24, 16, 16] (2 : I) 20) ![32, 28, 24, 24] sharpSub26_9_6
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 28, 24, 24] : IV) (2 : I) 20 = ![32, 28, 20, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_370_ok
  · have eq : Function.update (![28, 24, 16, 16] : IV) (2 : I) 20 = ![28, 24, 20, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_9_6_ok

def sharpLeaf26_366 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_366_ok : tree19 sharpRay26 (1 : ℤ) ![28, 28, 16, 16] ![32, 32, 20, 20] sharpLeaf26_366 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 28, 16, 16] ![32, 32, 20, 20] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_365 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_365_ok : tree19 sharpRay26 (1 : ℤ) ![28, 28, 16, 20] ![30, 32, 20, 24] sharpLeaf26_365 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 28, 16, 20] ![30, 32, 20, 24] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_364 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_364_ok : tree19 sharpRay26 (1 : ℤ) ![30, 28, 16, 20] ![32, 32, 20, 24] sharpLeaf26_364 := by
  change leaf19 sharpRay26 (1 : ℤ) ![30, 28, 16, 20] ![32, 32, 20, 24] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_9_11 : GridTree := .split 0 30 sharpLeaf26_365 sharpLeaf26_364
theorem sharpSub26_9_11_ok : tree19 sharpRay26 (1 : ℤ) ![28, 28, 16, 20] ![32, 32, 20, 24] sharpSub26_9_11 := by
  change (![28, 28, 16, 20] : IV) (0 : I) ≤ 30 ∧ 30 ≤ (![32, 32, 20, 24] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 28, 16, 20] (Function.update ![32, 32, 20, 24] (0 : I) 30) sharpLeaf26_365 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 28, 16, 20] (0 : I) 30) ![32, 32, 20, 24] sharpLeaf26_364
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 20, 24] : IV) (0 : I) 30 = ![30, 32, 20, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_365_ok
  · have eq : Function.update (![28, 28, 16, 20] : IV) (0 : I) 30 = ![30, 28, 16, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_364_ok

def sharpSub26_9_12 : GridTree := .split 3 20 sharpLeaf26_366 sharpSub26_9_11
theorem sharpSub26_9_12_ok : tree19 sharpRay26 (1 : ℤ) ![28, 28, 16, 16] ![32, 32, 20, 24] sharpSub26_9_12 := by
  change (![28, 28, 16, 16] : IV) (3 : I) ≤ 20 ∧ 20 ≤ (![32, 32, 20, 24] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 28, 16, 16] (Function.update ![32, 32, 20, 24] (3 : I) 20) sharpLeaf26_366 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 28, 16, 16] (3 : I) 20) ![32, 32, 20, 24] sharpSub26_9_11
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 20, 24] : IV) (3 : I) 20 = ![32, 32, 20, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_366_ok
  · have eq : Function.update (![28, 28, 16, 16] : IV) (3 : I) 20 = ![28, 28, 16, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_9_11_ok

def sharpLeaf26_363 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_363_ok : tree19 sharpRay26 (1 : ℤ) ![28, 28, 20, 16] ![30, 32, 24, 20] sharpLeaf26_363 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 28, 20, 16] ![30, 32, 24, 20] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_362 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_362_ok : tree19 sharpRay26 (1 : ℤ) ![30, 28, 20, 16] ![32, 32, 24, 20] sharpLeaf26_362 := by
  change leaf19 sharpRay26 (1 : ℤ) ![30, 28, 20, 16] ![32, 32, 24, 20] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_9_15 : GridTree := .split 0 30 sharpLeaf26_363 sharpLeaf26_362
theorem sharpSub26_9_15_ok : tree19 sharpRay26 (1 : ℤ) ![28, 28, 20, 16] ![32, 32, 24, 20] sharpSub26_9_15 := by
  change (![28, 28, 20, 16] : IV) (0 : I) ≤ 30 ∧ 30 ≤ (![32, 32, 24, 20] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 28, 20, 16] (Function.update ![32, 32, 24, 20] (0 : I) 30) sharpLeaf26_363 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 28, 20, 16] (0 : I) 30) ![32, 32, 24, 20] sharpLeaf26_362
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 24, 20] : IV) (0 : I) 30 = ![30, 32, 24, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_363_ok
  · have eq : Function.update (![28, 28, 20, 16] : IV) (0 : I) 30 = ![30, 28, 20, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_362_ok

def sharpLeaf26_361 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_361_ok : tree19 sharpRay26 (1 : ℤ) ![28, 28, 20, 20] ![32, 32, 24, 24] sharpLeaf26_361 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 28, 20, 20] ![32, 32, 24, 24] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_9_17 : GridTree := .split 3 20 sharpSub26_9_15 sharpLeaf26_361
theorem sharpSub26_9_17_ok : tree19 sharpRay26 (1 : ℤ) ![28, 28, 20, 16] ![32, 32, 24, 24] sharpSub26_9_17 := by
  change (![28, 28, 20, 16] : IV) (3 : I) ≤ 20 ∧ 20 ≤ (![32, 32, 24, 24] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 28, 20, 16] (Function.update ![32, 32, 24, 24] (3 : I) 20) sharpSub26_9_15 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 28, 20, 16] (3 : I) 20) ![32, 32, 24, 24] sharpLeaf26_361
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 24, 24] : IV) (3 : I) 20 = ![32, 32, 24, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_9_15_ok
  · have eq : Function.update (![28, 28, 20, 16] : IV) (3 : I) 20 = ![28, 28, 20, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_361_ok

def sharpSub26_9_18 : GridTree := .split 2 20 sharpSub26_9_12 sharpSub26_9_17
theorem sharpSub26_9_18_ok : tree19 sharpRay26 (1 : ℤ) ![28, 28, 16, 16] ![32, 32, 24, 24] sharpSub26_9_18 := by
  change (![28, 28, 16, 16] : IV) (2 : I) ≤ 20 ∧ 20 ≤ (![32, 32, 24, 24] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 28, 16, 16] (Function.update ![32, 32, 24, 24] (2 : I) 20) sharpSub26_9_12 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 28, 16, 16] (2 : I) 20) ![32, 32, 24, 24] sharpSub26_9_17
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 24, 24] : IV) (2 : I) 20 = ![32, 32, 20, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_9_12_ok
  · have eq : Function.update (![28, 28, 16, 16] : IV) (2 : I) 20 = ![28, 28, 20, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_9_17_ok

def sharpSub26_9_19 : GridTree := .split 1 28 sharpSub26_9_7 sharpSub26_9_18
theorem sharpSub26_9_19_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 16, 16] ![32, 32, 24, 24] sharpSub26_9_19 := by
  change (![28, 24, 16, 16] : IV) (1 : I) ≤ 28 ∧ 28 ≤ (![32, 32, 24, 24] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 24, 16, 16] (Function.update ![32, 32, 24, 24] (1 : I) 28) sharpSub26_9_7 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 24, 16, 16] (1 : I) 28) ![32, 32, 24, 24] sharpSub26_9_18
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 24, 24] : IV) (1 : I) 28 = ![32, 28, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_9_7_ok
  · have eq : Function.update (![28, 24, 16, 16] : IV) (1 : I) 28 = ![28, 28, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_9_18_ok

def sharpSub26_9_20 : GridTree := .split 0 28 sharpLeaf26_371 sharpSub26_9_19
theorem sharpSub26_9_20_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 16] ![32, 32, 24, 24] sharpSub26_9_20 := by
  change (![24, 24, 16, 16] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 32, 24, 24] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 16] (Function.update ![32, 32, 24, 24] (0 : I) 28) sharpLeaf26_371 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 16, 16] (0 : I) 28) ![32, 32, 24, 24] sharpSub26_9_19
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 24, 24] : IV) (0 : I) 28 = ![28, 32, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_371_ok
  · have eq : Function.update (![24, 24, 16, 16] : IV) (0 : I) 28 = ![28, 24, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_9_19_ok

end MathProofs.ConcaveCoverage.Box
