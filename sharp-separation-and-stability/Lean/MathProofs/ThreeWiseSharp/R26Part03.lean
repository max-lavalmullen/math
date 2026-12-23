import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_432 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_432_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 16, 0] ![24, 32, 32, 16] sharpLeaf26_432 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 16, 16, 0] ![24, 32, 32, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_431 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_431_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 16, 0] ![32, 24, 32, 16] sharpLeaf26_431 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 16, 16, 0] ![32, 24, 32, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_430 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_430_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 0] ![32, 32, 24, 16] sharpLeaf26_430 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 24, 16, 0] ![32, 32, 24, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_429 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_429_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 24, 0] ![32, 32, 32, 8] sharpLeaf26_429 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 24, 24, 0] ![32, 32, 32, 8] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_428 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_428_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 24, 8] ![28, 32, 32, 16] sharpLeaf26_428 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 24, 24, 8] ![28, 32, 32, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_427 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_427_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 24, 8] ![32, 28, 28, 16] sharpLeaf26_427 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 24, 24, 8] ![32, 28, 28, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_426 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_426_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 28, 8] ![32, 28, 32, 12] sharpLeaf26_426 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 24, 28, 8] ![32, 28, 32, 12] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_425 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_425_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 28, 12] ![30, 28, 32, 16] sharpLeaf26_425 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 24, 28, 12] ![30, 28, 32, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_424 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_424_ok : tree19 sharpRay26 (1 : ℤ) ![30, 24, 28, 12] ![32, 28, 32, 16] sharpLeaf26_424 := by
  change leaf19 sharpRay26 (1 : ℤ) ![30, 24, 28, 12] ![32, 28, 32, 16] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_3_9 : GridTree := .split 0 30 sharpLeaf26_425 sharpLeaf26_424
theorem sharpSub26_3_9_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 28, 12] ![32, 28, 32, 16] sharpSub26_3_9 := by
  change (![28, 24, 28, 12] : IV) (0 : I) ≤ 30 ∧ 30 ≤ (![32, 28, 32, 16] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 24, 28, 12] (Function.update ![32, 28, 32, 16] (0 : I) 30) sharpLeaf26_425 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 24, 28, 12] (0 : I) 30) ![32, 28, 32, 16] sharpLeaf26_424
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 28, 32, 16] : IV) (0 : I) 30 = ![30, 28, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_425_ok
  · have eq : Function.update (![28, 24, 28, 12] : IV) (0 : I) 30 = ![30, 24, 28, 12] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_424_ok

def sharpSub26_3_10 : GridTree := .split 3 12 sharpLeaf26_426 sharpSub26_3_9
theorem sharpSub26_3_10_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 28, 8] ![32, 28, 32, 16] sharpSub26_3_10 := by
  change (![28, 24, 28, 8] : IV) (3 : I) ≤ 12 ∧ 12 ≤ (![32, 28, 32, 16] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 24, 28, 8] (Function.update ![32, 28, 32, 16] (3 : I) 12) sharpLeaf26_426 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 24, 28, 8] (3 : I) 12) ![32, 28, 32, 16] sharpSub26_3_9
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 28, 32, 16] : IV) (3 : I) 12 = ![32, 28, 32, 12] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_426_ok
  · have eq : Function.update (![28, 24, 28, 8] : IV) (3 : I) 12 = ![28, 24, 28, 12] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_3_9_ok

def sharpSub26_3_11 : GridTree := .split 2 28 sharpLeaf26_427 sharpSub26_3_10
theorem sharpSub26_3_11_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 24, 8] ![32, 28, 32, 16] sharpSub26_3_11 := by
  change (![28, 24, 24, 8] : IV) (2 : I) ≤ 28 ∧ 28 ≤ (![32, 28, 32, 16] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 24, 24, 8] (Function.update ![32, 28, 32, 16] (2 : I) 28) sharpLeaf26_427 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 24, 24, 8] (2 : I) 28) ![32, 28, 32, 16] sharpSub26_3_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 28, 32, 16] : IV) (2 : I) 28 = ![32, 28, 28, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_427_ok
  · have eq : Function.update (![28, 24, 24, 8] : IV) (2 : I) 28 = ![28, 24, 28, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_3_10_ok

def sharpLeaf26_423 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_423_ok : tree19 sharpRay26 (1 : ℤ) ![28, 28, 24, 8] ![32, 32, 28, 12] sharpLeaf26_423 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 28, 24, 8] ![32, 32, 28, 12] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_422 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_422_ok : tree19 sharpRay26 (1 : ℤ) ![28, 28, 24, 12] ![30, 32, 28, 16] sharpLeaf26_422 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 28, 24, 12] ![30, 32, 28, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_421 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_421_ok : tree19 sharpRay26 (1 : ℤ) ![30, 28, 24, 12] ![32, 32, 28, 16] sharpLeaf26_421 := by
  change leaf19 sharpRay26 (1 : ℤ) ![30, 28, 24, 12] ![32, 32, 28, 16] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_3_15 : GridTree := .split 0 30 sharpLeaf26_422 sharpLeaf26_421
theorem sharpSub26_3_15_ok : tree19 sharpRay26 (1 : ℤ) ![28, 28, 24, 12] ![32, 32, 28, 16] sharpSub26_3_15 := by
  change (![28, 28, 24, 12] : IV) (0 : I) ≤ 30 ∧ 30 ≤ (![32, 32, 28, 16] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 28, 24, 12] (Function.update ![32, 32, 28, 16] (0 : I) 30) sharpLeaf26_422 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 28, 24, 12] (0 : I) 30) ![32, 32, 28, 16] sharpLeaf26_421
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 28, 16] : IV) (0 : I) 30 = ![30, 32, 28, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_422_ok
  · have eq : Function.update (![28, 28, 24, 12] : IV) (0 : I) 30 = ![30, 28, 24, 12] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_421_ok

def sharpSub26_3_16 : GridTree := .split 3 12 sharpLeaf26_423 sharpSub26_3_15
theorem sharpSub26_3_16_ok : tree19 sharpRay26 (1 : ℤ) ![28, 28, 24, 8] ![32, 32, 28, 16] sharpSub26_3_16 := by
  change (![28, 28, 24, 8] : IV) (3 : I) ≤ 12 ∧ 12 ≤ (![32, 32, 28, 16] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 28, 24, 8] (Function.update ![32, 32, 28, 16] (3 : I) 12) sharpLeaf26_423 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 28, 24, 8] (3 : I) 12) ![32, 32, 28, 16] sharpSub26_3_15
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 28, 16] : IV) (3 : I) 12 = ![32, 32, 28, 12] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_423_ok
  · have eq : Function.update (![28, 28, 24, 8] : IV) (3 : I) 12 = ![28, 28, 24, 12] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_3_15_ok

def sharpLeaf26_420 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_420_ok : tree19 sharpRay26 (1 : ℤ) ![28, 28, 28, 8] ![32, 32, 32, 16] sharpLeaf26_420 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 28, 28, 8] ![32, 32, 32, 16] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_3_18 : GridTree := .split 2 28 sharpSub26_3_16 sharpLeaf26_420
theorem sharpSub26_3_18_ok : tree19 sharpRay26 (1 : ℤ) ![28, 28, 24, 8] ![32, 32, 32, 16] sharpSub26_3_18 := by
  change (![28, 28, 24, 8] : IV) (2 : I) ≤ 28 ∧ 28 ≤ (![32, 32, 32, 16] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 28, 24, 8] (Function.update ![32, 32, 32, 16] (2 : I) 28) sharpSub26_3_16 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 28, 24, 8] (2 : I) 28) ![32, 32, 32, 16] sharpLeaf26_420
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 16] : IV) (2 : I) 28 = ![32, 32, 28, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_3_16_ok
  · have eq : Function.update (![28, 28, 24, 8] : IV) (2 : I) 28 = ![28, 28, 28, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_420_ok

def sharpSub26_3_19 : GridTree := .split 1 28 sharpSub26_3_11 sharpSub26_3_18
theorem sharpSub26_3_19_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 24, 8] ![32, 32, 32, 16] sharpSub26_3_19 := by
  change (![28, 24, 24, 8] : IV) (1 : I) ≤ 28 ∧ 28 ≤ (![32, 32, 32, 16] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 24, 24, 8] (Function.update ![32, 32, 32, 16] (1 : I) 28) sharpSub26_3_11 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 24, 24, 8] (1 : I) 28) ![32, 32, 32, 16] sharpSub26_3_18
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 16] : IV) (1 : I) 28 = ![32, 28, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_3_11_ok
  · have eq : Function.update (![28, 24, 24, 8] : IV) (1 : I) 28 = ![28, 28, 24, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_3_18_ok

def sharpSub26_3_20 : GridTree := .split 0 28 sharpLeaf26_428 sharpSub26_3_19
theorem sharpSub26_3_20_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 24, 8] ![32, 32, 32, 16] sharpSub26_3_20 := by
  change (![24, 24, 24, 8] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 32, 32, 16] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 24, 8] (Function.update ![32, 32, 32, 16] (0 : I) 28) sharpLeaf26_428 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 24, 8] (0 : I) 28) ![32, 32, 32, 16] sharpSub26_3_19
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 16] : IV) (0 : I) 28 = ![28, 32, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_428_ok
  · have eq : Function.update (![24, 24, 24, 8] : IV) (0 : I) 28 = ![28, 24, 24, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_3_19_ok

def sharpSub26_3_21 : GridTree := .split 3 8 sharpLeaf26_429 sharpSub26_3_20
theorem sharpSub26_3_21_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 24, 0] ![32, 32, 32, 16] sharpSub26_3_21 := by
  change (![24, 24, 24, 0] : IV) (3 : I) ≤ 8 ∧ 8 ≤ (![32, 32, 32, 16] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 24, 0] (Function.update ![32, 32, 32, 16] (3 : I) 8) sharpLeaf26_429 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 24, 0] (3 : I) 8) ![32, 32, 32, 16] sharpSub26_3_20
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 16] : IV) (3 : I) 8 = ![32, 32, 32, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_429_ok
  · have eq : Function.update (![24, 24, 24, 0] : IV) (3 : I) 8 = ![24, 24, 24, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_3_20_ok

def sharpSub26_3_22 : GridTree := .split 2 24 sharpLeaf26_430 sharpSub26_3_21
theorem sharpSub26_3_22_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 0] ![32, 32, 32, 16] sharpSub26_3_22 := by
  change (![24, 24, 16, 0] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 32, 16] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 16, 0] (Function.update ![32, 32, 32, 16] (2 : I) 24) sharpLeaf26_430 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 16, 0] (2 : I) 24) ![32, 32, 32, 16] sharpSub26_3_21
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 16] : IV) (2 : I) 24 = ![32, 32, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_430_ok
  · have eq : Function.update (![24, 24, 16, 0] : IV) (2 : I) 24 = ![24, 24, 24, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_3_21_ok

def sharpSub26_3_23 : GridTree := .split 1 24 sharpLeaf26_431 sharpSub26_3_22
theorem sharpSub26_3_23_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 16, 0] ![32, 32, 32, 16] sharpSub26_3_23 := by
  change (![24, 16, 16, 0] : IV) (1 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 32, 16] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 16, 0] (Function.update ![32, 32, 32, 16] (1 : I) 24) sharpLeaf26_431 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 16, 0] (1 : I) 24) ![32, 32, 32, 16] sharpSub26_3_22
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 16] : IV) (1 : I) 24 = ![32, 24, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_431_ok
  · have eq : Function.update (![24, 16, 16, 0] : IV) (1 : I) 24 = ![24, 24, 16, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_3_22_ok

def sharpSub26_3_24 : GridTree := .split 0 24 sharpLeaf26_432 sharpSub26_3_23
theorem sharpSub26_3_24_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 16, 0] ![32, 32, 32, 16] sharpSub26_3_24 := by
  change (![16, 16, 16, 0] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 32, 16] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 16, 16, 0] (Function.update ![32, 32, 32, 16] (0 : I) 24) sharpLeaf26_432 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 16, 16, 0] (0 : I) 24) ![32, 32, 32, 16] sharpSub26_3_23
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 16] : IV) (0 : I) 24 = ![24, 32, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_432_ok
  · have eq : Function.update (![16, 16, 16, 0] : IV) (0 : I) 24 = ![24, 16, 16, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_3_23_ok

end MathProofs.ConcaveCoverage.Box
