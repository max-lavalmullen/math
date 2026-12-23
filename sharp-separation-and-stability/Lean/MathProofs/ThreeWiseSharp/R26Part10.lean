import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_360 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_360_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 24] ![28, 28, 20, 32] sharpLeaf26_360 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 24, 16, 24] ![28, 28, 20, 32] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_359 : GridTree := .leaf (some (15 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_359_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 20, 24] ![28, 28, 24, 28] sharpLeaf26_359 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 24, 20, 24] ![28, 28, 24, 28] (some (15 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_358 : GridTree := .leaf (some (10 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_358_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 20, 28] ![26, 28, 24, 32] sharpLeaf26_358 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 24, 20, 28] ![26, 28, 24, 32] (some (10 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_357 : GridTree := .leaf (some (6 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_357_ok : tree19 sharpRay26 (1 : ℤ) ![26, 24, 20, 28] ![28, 28, 24, 32] sharpLeaf26_357 := by
  change leaf19 sharpRay26 (1 : ℤ) ![26, 24, 20, 28] ![28, 28, 24, 32] (some (6 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_10_4 : GridTree := .split 0 26 sharpLeaf26_358 sharpLeaf26_357
theorem sharpSub26_10_4_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 20, 28] ![28, 28, 24, 32] sharpSub26_10_4 := by
  change (![24, 24, 20, 28] : IV) (0 : I) ≤ 26 ∧ 26 ≤ (![28, 28, 24, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 20, 28] (Function.update ![28, 28, 24, 32] (0 : I) 26) sharpLeaf26_358 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 20, 28] (0 : I) 26) ![28, 28, 24, 32] sharpLeaf26_357
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 28, 24, 32] : IV) (0 : I) 26 = ![26, 28, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_358_ok
  · have eq : Function.update (![24, 24, 20, 28] : IV) (0 : I) 26 = ![26, 24, 20, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_357_ok

def sharpSub26_10_5 : GridTree := .split 3 28 sharpLeaf26_359 sharpSub26_10_4
theorem sharpSub26_10_5_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 20, 24] ![28, 28, 24, 32] sharpSub26_10_5 := by
  change (![24, 24, 20, 24] : IV) (3 : I) ≤ 28 ∧ 28 ≤ (![28, 28, 24, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 20, 24] (Function.update ![28, 28, 24, 32] (3 : I) 28) sharpLeaf26_359 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 20, 24] (3 : I) 28) ![28, 28, 24, 32] sharpSub26_10_4
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 28, 24, 32] : IV) (3 : I) 28 = ![28, 28, 24, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_359_ok
  · have eq : Function.update (![24, 24, 20, 24] : IV) (3 : I) 28 = ![24, 24, 20, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_10_4_ok

def sharpSub26_10_6 : GridTree := .split 2 20 sharpLeaf26_360 sharpSub26_10_5
theorem sharpSub26_10_6_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 24] ![28, 28, 24, 32] sharpSub26_10_6 := by
  change (![24, 24, 16, 24] : IV) (2 : I) ≤ 20 ∧ 20 ≤ (![28, 28, 24, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 24] (Function.update ![28, 28, 24, 32] (2 : I) 20) sharpLeaf26_360 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 16, 24] (2 : I) 20) ![28, 28, 24, 32] sharpSub26_10_5
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 28, 24, 32] : IV) (2 : I) 20 = ![28, 28, 20, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_360_ok
  · have eq : Function.update (![24, 24, 16, 24] : IV) (2 : I) 20 = ![24, 24, 20, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_10_5_ok

def sharpLeaf26_356 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_356_ok : tree19 sharpRay26 (1 : ℤ) ![24, 28, 16, 24] ![28, 32, 20, 28] sharpLeaf26_356 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 28, 16, 24] ![28, 32, 20, 28] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_355 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_355_ok : tree19 sharpRay26 (1 : ℤ) ![24, 28, 16, 28] ![26, 32, 20, 32] sharpLeaf26_355 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 28, 16, 28] ![26, 32, 20, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_354 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_354_ok : tree19 sharpRay26 (1 : ℤ) ![26, 28, 16, 28] ![28, 32, 20, 32] sharpLeaf26_354 := by
  change leaf19 sharpRay26 (1 : ℤ) ![26, 28, 16, 28] ![28, 32, 20, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_10_10 : GridTree := .split 0 26 sharpLeaf26_355 sharpLeaf26_354
theorem sharpSub26_10_10_ok : tree19 sharpRay26 (1 : ℤ) ![24, 28, 16, 28] ![28, 32, 20, 32] sharpSub26_10_10 := by
  change (![24, 28, 16, 28] : IV) (0 : I) ≤ 26 ∧ 26 ≤ (![28, 32, 20, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 28, 16, 28] (Function.update ![28, 32, 20, 32] (0 : I) 26) sharpLeaf26_355 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 28, 16, 28] (0 : I) 26) ![28, 32, 20, 32] sharpLeaf26_354
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 32, 20, 32] : IV) (0 : I) 26 = ![26, 32, 20, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_355_ok
  · have eq : Function.update (![24, 28, 16, 28] : IV) (0 : I) 26 = ![26, 28, 16, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_354_ok

def sharpSub26_10_11 : GridTree := .split 3 28 sharpLeaf26_356 sharpSub26_10_10
theorem sharpSub26_10_11_ok : tree19 sharpRay26 (1 : ℤ) ![24, 28, 16, 24] ![28, 32, 20, 32] sharpSub26_10_11 := by
  change (![24, 28, 16, 24] : IV) (3 : I) ≤ 28 ∧ 28 ≤ (![28, 32, 20, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 28, 16, 24] (Function.update ![28, 32, 20, 32] (3 : I) 28) sharpLeaf26_356 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 28, 16, 24] (3 : I) 28) ![28, 32, 20, 32] sharpSub26_10_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 32, 20, 32] : IV) (3 : I) 28 = ![28, 32, 20, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_356_ok
  · have eq : Function.update (![24, 28, 16, 24] : IV) (3 : I) 28 = ![24, 28, 16, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_10_10_ok

def sharpLeaf26_353 : GridTree := .leaf (some (10 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_353_ok : tree19 sharpRay26 (1 : ℤ) ![24, 28, 20, 24] ![26, 32, 24, 28] sharpLeaf26_353 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 28, 20, 24] ![26, 32, 24, 28] (some (10 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_352 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_352_ok : tree19 sharpRay26 (1 : ℤ) ![26, 28, 20, 24] ![28, 32, 24, 28] sharpLeaf26_352 := by
  change leaf19 sharpRay26 (1 : ℤ) ![26, 28, 20, 24] ![28, 32, 24, 28] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_10_14 : GridTree := .split 0 26 sharpLeaf26_353 sharpLeaf26_352
theorem sharpSub26_10_14_ok : tree19 sharpRay26 (1 : ℤ) ![24, 28, 20, 24] ![28, 32, 24, 28] sharpSub26_10_14 := by
  change (![24, 28, 20, 24] : IV) (0 : I) ≤ 26 ∧ 26 ≤ (![28, 32, 24, 28] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 28, 20, 24] (Function.update ![28, 32, 24, 28] (0 : I) 26) sharpLeaf26_353 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 28, 20, 24] (0 : I) 26) ![28, 32, 24, 28] sharpLeaf26_352
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 32, 24, 28] : IV) (0 : I) 26 = ![26, 32, 24, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_353_ok
  · have eq : Function.update (![24, 28, 20, 24] : IV) (0 : I) 26 = ![26, 28, 20, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_352_ok

def sharpLeaf26_351 : GridTree := .leaf (some (10 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_351_ok : tree19 sharpRay26 (1 : ℤ) ![24, 28, 20, 28] ![28, 32, 24, 32] sharpLeaf26_351 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 28, 20, 28] ![28, 32, 24, 32] (some (10 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_10_16 : GridTree := .split 3 28 sharpSub26_10_14 sharpLeaf26_351
theorem sharpSub26_10_16_ok : tree19 sharpRay26 (1 : ℤ) ![24, 28, 20, 24] ![28, 32, 24, 32] sharpSub26_10_16 := by
  change (![24, 28, 20, 24] : IV) (3 : I) ≤ 28 ∧ 28 ≤ (![28, 32, 24, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 28, 20, 24] (Function.update ![28, 32, 24, 32] (3 : I) 28) sharpSub26_10_14 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 28, 20, 24] (3 : I) 28) ![28, 32, 24, 32] sharpLeaf26_351
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 32, 24, 32] : IV) (3 : I) 28 = ![28, 32, 24, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_10_14_ok
  · have eq : Function.update (![24, 28, 20, 24] : IV) (3 : I) 28 = ![24, 28, 20, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_351_ok

def sharpSub26_10_17 : GridTree := .split 2 20 sharpSub26_10_11 sharpSub26_10_16
theorem sharpSub26_10_17_ok : tree19 sharpRay26 (1 : ℤ) ![24, 28, 16, 24] ![28, 32, 24, 32] sharpSub26_10_17 := by
  change (![24, 28, 16, 24] : IV) (2 : I) ≤ 20 ∧ 20 ≤ (![28, 32, 24, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 28, 16, 24] (Function.update ![28, 32, 24, 32] (2 : I) 20) sharpSub26_10_11 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 28, 16, 24] (2 : I) 20) ![28, 32, 24, 32] sharpSub26_10_16
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 32, 24, 32] : IV) (2 : I) 20 = ![28, 32, 20, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_10_11_ok
  · have eq : Function.update (![24, 28, 16, 24] : IV) (2 : I) 20 = ![24, 28, 20, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_10_16_ok

def sharpSub26_10_18 : GridTree := .split 1 28 sharpSub26_10_6 sharpSub26_10_17
theorem sharpSub26_10_18_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 24] ![28, 32, 24, 32] sharpSub26_10_18 := by
  change (![24, 24, 16, 24] : IV) (1 : I) ≤ 28 ∧ 28 ≤ (![28, 32, 24, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 24] (Function.update ![28, 32, 24, 32] (1 : I) 28) sharpSub26_10_6 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 16, 24] (1 : I) 28) ![28, 32, 24, 32] sharpSub26_10_17
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 32, 24, 32] : IV) (1 : I) 28 = ![28, 28, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_10_6_ok
  · have eq : Function.update (![24, 24, 16, 24] : IV) (1 : I) 28 = ![24, 28, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_10_17_ok

end MathProofs.ConcaveCoverage.Box
