import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_419 : GridTree := .leaf (some (12 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_419_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 16, 16] ![24, 24, 32, 32] sharpLeaf26_419 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 16, 16, 16] ![24, 24, 32, 32] (some (12 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_418 : GridTree := .leaf (some (10 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_418_ok : tree19 sharpRay26 (1 : ℤ) ![16, 24, 16, 16] ![24, 32, 24, 32] sharpLeaf26_418 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 24, 16, 16] ![24, 32, 24, 32] (some (10 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_417 : GridTree := .leaf (some (9 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_417_ok : tree19 sharpRay26 (1 : ℤ) ![16, 24, 24, 16] ![24, 32, 32, 24] sharpLeaf26_417 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 24, 24, 16] ![24, 32, 32, 24] (some (9 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_416 : GridTree := .leaf (some (9 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_416_ok : tree19 sharpRay26 (1 : ℤ) ![16, 24, 24, 24] ![20, 32, 32, 32] sharpLeaf26_416 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 24, 24, 24] ![20, 32, 32, 32] (some (9 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_415 : GridTree := .leaf (some (10 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_415_ok : tree19 sharpRay26 (1 : ℤ) ![20, 24, 24, 24] ![24, 28, 28, 32] sharpLeaf26_415 := by
  change leaf19 sharpRay26 (1 : ℤ) ![20, 24, 24, 24] ![24, 28, 28, 32] (some (10 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_414 : GridTree := .leaf (some (9 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_414_ok : tree19 sharpRay26 (1 : ℤ) ![20, 24, 28, 24] ![24, 28, 32, 28] sharpLeaf26_414 := by
  change leaf19 sharpRay26 (1 : ℤ) ![20, 24, 28, 24] ![24, 28, 32, 28] (some (9 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_413 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_413_ok : tree19 sharpRay26 (1 : ℤ) ![20, 24, 28, 28] ![24, 28, 32, 32] sharpLeaf26_413 := by
  change leaf19 sharpRay26 (1 : ℤ) ![20, 24, 28, 28] ![24, 28, 32, 32] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_4_7 : GridTree := .split 3 28 sharpLeaf26_414 sharpLeaf26_413
theorem sharpSub26_4_7_ok : tree19 sharpRay26 (1 : ℤ) ![20, 24, 28, 24] ![24, 28, 32, 32] sharpSub26_4_7 := by
  change (![20, 24, 28, 24] : IV) (3 : I) ≤ 28 ∧ 28 ≤ (![24, 28, 32, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![20, 24, 28, 24] (Function.update ![24, 28, 32, 32] (3 : I) 28) sharpLeaf26_414 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![20, 24, 28, 24] (3 : I) 28) ![24, 28, 32, 32] sharpLeaf26_413
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 28, 32, 32] : IV) (3 : I) 28 = ![24, 28, 32, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_414_ok
  · have eq : Function.update (![20, 24, 28, 24] : IV) (3 : I) 28 = ![20, 24, 28, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_413_ok

def sharpSub26_4_8 : GridTree := .split 2 28 sharpLeaf26_415 sharpSub26_4_7
theorem sharpSub26_4_8_ok : tree19 sharpRay26 (1 : ℤ) ![20, 24, 24, 24] ![24, 28, 32, 32] sharpSub26_4_8 := by
  change (![20, 24, 24, 24] : IV) (2 : I) ≤ 28 ∧ 28 ≤ (![24, 28, 32, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![20, 24, 24, 24] (Function.update ![24, 28, 32, 32] (2 : I) 28) sharpLeaf26_415 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![20, 24, 24, 24] (2 : I) 28) ![24, 28, 32, 32] sharpSub26_4_7
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 28, 32, 32] : IV) (2 : I) 28 = ![24, 28, 28, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_415_ok
  · have eq : Function.update (![20, 24, 24, 24] : IV) (2 : I) 28 = ![20, 24, 28, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_4_7_ok

def sharpLeaf26_412 : GridTree := .leaf (some (9 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_412_ok : tree19 sharpRay26 (1 : ℤ) ![20, 28, 24, 24] ![24, 32, 28, 28] sharpLeaf26_412 := by
  change leaf19 sharpRay26 (1 : ℤ) ![20, 28, 24, 24] ![24, 32, 28, 28] (some (9 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_411 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_411_ok : tree19 sharpRay26 (1 : ℤ) ![20, 28, 24, 28] ![24, 32, 28, 32] sharpLeaf26_411 := by
  change leaf19 sharpRay26 (1 : ℤ) ![20, 28, 24, 28] ![24, 32, 28, 32] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_4_11 : GridTree := .split 3 28 sharpLeaf26_412 sharpLeaf26_411
theorem sharpSub26_4_11_ok : tree19 sharpRay26 (1 : ℤ) ![20, 28, 24, 24] ![24, 32, 28, 32] sharpSub26_4_11 := by
  change (![20, 28, 24, 24] : IV) (3 : I) ≤ 28 ∧ 28 ≤ (![24, 32, 28, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![20, 28, 24, 24] (Function.update ![24, 32, 28, 32] (3 : I) 28) sharpLeaf26_412 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![20, 28, 24, 24] (3 : I) 28) ![24, 32, 28, 32] sharpLeaf26_411
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 28, 32] : IV) (3 : I) 28 = ![24, 32, 28, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_412_ok
  · have eq : Function.update (![20, 28, 24, 24] : IV) (3 : I) 28 = ![20, 28, 24, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_411_ok

def sharpLeaf26_410 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_410_ok : tree19 sharpRay26 (1 : ℤ) ![20, 28, 28, 24] ![24, 32, 32, 32] sharpLeaf26_410 := by
  change leaf19 sharpRay26 (1 : ℤ) ![20, 28, 28, 24] ![24, 32, 32, 32] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_4_13 : GridTree := .split 2 28 sharpSub26_4_11 sharpLeaf26_410
theorem sharpSub26_4_13_ok : tree19 sharpRay26 (1 : ℤ) ![20, 28, 24, 24] ![24, 32, 32, 32] sharpSub26_4_13 := by
  change (![20, 28, 24, 24] : IV) (2 : I) ≤ 28 ∧ 28 ≤ (![24, 32, 32, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![20, 28, 24, 24] (Function.update ![24, 32, 32, 32] (2 : I) 28) sharpSub26_4_11 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![20, 28, 24, 24] (2 : I) 28) ![24, 32, 32, 32] sharpLeaf26_410
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 32, 32] : IV) (2 : I) 28 = ![24, 32, 28, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_4_11_ok
  · have eq : Function.update (![20, 28, 24, 24] : IV) (2 : I) 28 = ![20, 28, 28, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_410_ok

def sharpSub26_4_14 : GridTree := .split 1 28 sharpSub26_4_8 sharpSub26_4_13
theorem sharpSub26_4_14_ok : tree19 sharpRay26 (1 : ℤ) ![20, 24, 24, 24] ![24, 32, 32, 32] sharpSub26_4_14 := by
  change (![20, 24, 24, 24] : IV) (1 : I) ≤ 28 ∧ 28 ≤ (![24, 32, 32, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![20, 24, 24, 24] (Function.update ![24, 32, 32, 32] (1 : I) 28) sharpSub26_4_8 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![20, 24, 24, 24] (1 : I) 28) ![24, 32, 32, 32] sharpSub26_4_13
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 32, 32] : IV) (1 : I) 28 = ![24, 28, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_4_8_ok
  · have eq : Function.update (![20, 24, 24, 24] : IV) (1 : I) 28 = ![20, 28, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_4_13_ok

def sharpSub26_4_15 : GridTree := .split 0 20 sharpLeaf26_416 sharpSub26_4_14
theorem sharpSub26_4_15_ok : tree19 sharpRay26 (1 : ℤ) ![16, 24, 24, 24] ![24, 32, 32, 32] sharpSub26_4_15 := by
  change (![16, 24, 24, 24] : IV) (0 : I) ≤ 20 ∧ 20 ≤ (![24, 32, 32, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 24, 24, 24] (Function.update ![24, 32, 32, 32] (0 : I) 20) sharpLeaf26_416 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 24, 24, 24] (0 : I) 20) ![24, 32, 32, 32] sharpSub26_4_14
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 32, 32] : IV) (0 : I) 20 = ![20, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_416_ok
  · have eq : Function.update (![16, 24, 24, 24] : IV) (0 : I) 20 = ![20, 24, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_4_14_ok

def sharpSub26_4_16 : GridTree := .split 3 24 sharpLeaf26_417 sharpSub26_4_15
theorem sharpSub26_4_16_ok : tree19 sharpRay26 (1 : ℤ) ![16, 24, 24, 16] ![24, 32, 32, 32] sharpSub26_4_16 := by
  change (![16, 24, 24, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![24, 32, 32, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 24, 24, 16] (Function.update ![24, 32, 32, 32] (3 : I) 24) sharpLeaf26_417 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 24, 24, 16] (3 : I) 24) ![24, 32, 32, 32] sharpSub26_4_15
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 32, 32] : IV) (3 : I) 24 = ![24, 32, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_417_ok
  · have eq : Function.update (![16, 24, 24, 16] : IV) (3 : I) 24 = ![16, 24, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_4_15_ok

def sharpSub26_4_17 : GridTree := .split 2 24 sharpLeaf26_418 sharpSub26_4_16
theorem sharpSub26_4_17_ok : tree19 sharpRay26 (1 : ℤ) ![16, 24, 16, 16] ![24, 32, 32, 32] sharpSub26_4_17 := by
  change (![16, 24, 16, 16] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![24, 32, 32, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 24, 16, 16] (Function.update ![24, 32, 32, 32] (2 : I) 24) sharpLeaf26_418 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 24, 16, 16] (2 : I) 24) ![24, 32, 32, 32] sharpSub26_4_16
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 32, 32] : IV) (2 : I) 24 = ![24, 32, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_418_ok
  · have eq : Function.update (![16, 24, 16, 16] : IV) (2 : I) 24 = ![16, 24, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_4_16_ok

def sharpSub26_4_18 : GridTree := .split 1 24 sharpLeaf26_419 sharpSub26_4_17
theorem sharpSub26_4_18_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 16, 16] ![24, 32, 32, 32] sharpSub26_4_18 := by
  change (![16, 16, 16, 16] : IV) (1 : I) ≤ 24 ∧ 24 ≤ (![24, 32, 32, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 16, 16, 16] (Function.update ![24, 32, 32, 32] (1 : I) 24) sharpLeaf26_419 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 16, 16, 16] (1 : I) 24) ![24, 32, 32, 32] sharpSub26_4_17
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 32, 32] : IV) (1 : I) 24 = ![24, 24, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_419_ok
  · have eq : Function.update (![16, 16, 16, 16] : IV) (1 : I) 24 = ![16, 24, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_4_17_ok

end MathProofs.ConcaveCoverage.Box
