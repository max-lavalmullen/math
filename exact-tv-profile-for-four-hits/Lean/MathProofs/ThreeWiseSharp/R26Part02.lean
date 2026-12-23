import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_446 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_446_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 0, 0] ![32, 32, 16, 16] sharpLeaf26_446 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 16, 0, 0] ![32, 32, 16, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_445 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_445_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 0, 16] ![24, 32, 16, 32] sharpLeaf26_445 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 16, 0, 16] ![24, 32, 16, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_444 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_444_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 0, 16] ![32, 24, 16, 32] sharpLeaf26_444 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 16, 0, 16] ![32, 24, 16, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_443 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_443_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 0, 16] ![32, 32, 8, 32] sharpLeaf26_443 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 24, 0, 16] ![32, 32, 8, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_442 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_442_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 8, 16] ![32, 32, 16, 24] sharpLeaf26_442 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 24, 8, 16] ![32, 32, 16, 24] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_441 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_441_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 8, 24] ![28, 32, 16, 32] sharpLeaf26_441 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 24, 8, 24] ![28, 32, 16, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_440 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_440_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 8, 24] ![32, 28, 12, 32] sharpLeaf26_440 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 24, 8, 24] ![32, 28, 12, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_439 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_439_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 12, 24] ![32, 28, 16, 28] sharpLeaf26_439 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 24, 12, 24] ![32, 28, 16, 28] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_438 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_438_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 12, 28] ![30, 28, 16, 32] sharpLeaf26_438 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 24, 12, 28] ![30, 28, 16, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_437 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_437_ok : tree19 sharpRay26 (1 : ℤ) ![30, 24, 12, 28] ![32, 28, 16, 32] sharpLeaf26_437 := by
  change leaf19 sharpRay26 (1 : ℤ) ![30, 24, 12, 28] ![32, 28, 16, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_2_10 : GridTree := .split 0 30 sharpLeaf26_438 sharpLeaf26_437
theorem sharpSub26_2_10_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 12, 28] ![32, 28, 16, 32] sharpSub26_2_10 := by
  change (![28, 24, 12, 28] : IV) (0 : I) ≤ 30 ∧ 30 ≤ (![32, 28, 16, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 24, 12, 28] (Function.update ![32, 28, 16, 32] (0 : I) 30) sharpLeaf26_438 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 24, 12, 28] (0 : I) 30) ![32, 28, 16, 32] sharpLeaf26_437
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 28, 16, 32] : IV) (0 : I) 30 = ![30, 28, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_438_ok
  · have eq : Function.update (![28, 24, 12, 28] : IV) (0 : I) 30 = ![30, 24, 12, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_437_ok

def sharpSub26_2_11 : GridTree := .split 3 28 sharpLeaf26_439 sharpSub26_2_10
theorem sharpSub26_2_11_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 12, 24] ![32, 28, 16, 32] sharpSub26_2_11 := by
  change (![28, 24, 12, 24] : IV) (3 : I) ≤ 28 ∧ 28 ≤ (![32, 28, 16, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 24, 12, 24] (Function.update ![32, 28, 16, 32] (3 : I) 28) sharpLeaf26_439 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 24, 12, 24] (3 : I) 28) ![32, 28, 16, 32] sharpSub26_2_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 28, 16, 32] : IV) (3 : I) 28 = ![32, 28, 16, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_439_ok
  · have eq : Function.update (![28, 24, 12, 24] : IV) (3 : I) 28 = ![28, 24, 12, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_2_10_ok

def sharpSub26_2_12 : GridTree := .split 2 12 sharpLeaf26_440 sharpSub26_2_11
theorem sharpSub26_2_12_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 8, 24] ![32, 28, 16, 32] sharpSub26_2_12 := by
  change (![28, 24, 8, 24] : IV) (2 : I) ≤ 12 ∧ 12 ≤ (![32, 28, 16, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 24, 8, 24] (Function.update ![32, 28, 16, 32] (2 : I) 12) sharpLeaf26_440 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 24, 8, 24] (2 : I) 12) ![32, 28, 16, 32] sharpSub26_2_11
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 28, 16, 32] : IV) (2 : I) 12 = ![32, 28, 12, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_440_ok
  · have eq : Function.update (![28, 24, 8, 24] : IV) (2 : I) 12 = ![28, 24, 12, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_2_11_ok

def sharpLeaf26_436 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_436_ok : tree19 sharpRay26 (1 : ℤ) ![28, 28, 8, 24] ![32, 32, 12, 32] sharpLeaf26_436 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 28, 8, 24] ![32, 32, 12, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_435 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_435_ok : tree19 sharpRay26 (1 : ℤ) ![28, 28, 12, 24] ![30, 32, 16, 28] sharpLeaf26_435 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 28, 12, 24] ![30, 32, 16, 28] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_434 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_434_ok : tree19 sharpRay26 (1 : ℤ) ![30, 28, 12, 24] ![32, 32, 16, 28] sharpLeaf26_434 := by
  change leaf19 sharpRay26 (1 : ℤ) ![30, 28, 12, 24] ![32, 32, 16, 28] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_2_16 : GridTree := .split 0 30 sharpLeaf26_435 sharpLeaf26_434
theorem sharpSub26_2_16_ok : tree19 sharpRay26 (1 : ℤ) ![28, 28, 12, 24] ![32, 32, 16, 28] sharpSub26_2_16 := by
  change (![28, 28, 12, 24] : IV) (0 : I) ≤ 30 ∧ 30 ≤ (![32, 32, 16, 28] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 28, 12, 24] (Function.update ![32, 32, 16, 28] (0 : I) 30) sharpLeaf26_435 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 28, 12, 24] (0 : I) 30) ![32, 32, 16, 28] sharpLeaf26_434
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 16, 28] : IV) (0 : I) 30 = ![30, 32, 16, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_435_ok
  · have eq : Function.update (![28, 28, 12, 24] : IV) (0 : I) 30 = ![30, 28, 12, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_434_ok

def sharpLeaf26_433 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_433_ok : tree19 sharpRay26 (1 : ℤ) ![28, 28, 12, 28] ![32, 32, 16, 32] sharpLeaf26_433 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 28, 12, 28] ![32, 32, 16, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_2_18 : GridTree := .split 3 28 sharpSub26_2_16 sharpLeaf26_433
theorem sharpSub26_2_18_ok : tree19 sharpRay26 (1 : ℤ) ![28, 28, 12, 24] ![32, 32, 16, 32] sharpSub26_2_18 := by
  change (![28, 28, 12, 24] : IV) (3 : I) ≤ 28 ∧ 28 ≤ (![32, 32, 16, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 28, 12, 24] (Function.update ![32, 32, 16, 32] (3 : I) 28) sharpSub26_2_16 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 28, 12, 24] (3 : I) 28) ![32, 32, 16, 32] sharpLeaf26_433
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 16, 32] : IV) (3 : I) 28 = ![32, 32, 16, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_2_16_ok
  · have eq : Function.update (![28, 28, 12, 24] : IV) (3 : I) 28 = ![28, 28, 12, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_433_ok

def sharpSub26_2_19 : GridTree := .split 2 12 sharpLeaf26_436 sharpSub26_2_18
theorem sharpSub26_2_19_ok : tree19 sharpRay26 (1 : ℤ) ![28, 28, 8, 24] ![32, 32, 16, 32] sharpSub26_2_19 := by
  change (![28, 28, 8, 24] : IV) (2 : I) ≤ 12 ∧ 12 ≤ (![32, 32, 16, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 28, 8, 24] (Function.update ![32, 32, 16, 32] (2 : I) 12) sharpLeaf26_436 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 28, 8, 24] (2 : I) 12) ![32, 32, 16, 32] sharpSub26_2_18
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 16, 32] : IV) (2 : I) 12 = ![32, 32, 12, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_436_ok
  · have eq : Function.update (![28, 28, 8, 24] : IV) (2 : I) 12 = ![28, 28, 12, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_2_18_ok

def sharpSub26_2_20 : GridTree := .split 1 28 sharpSub26_2_12 sharpSub26_2_19
theorem sharpSub26_2_20_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 8, 24] ![32, 32, 16, 32] sharpSub26_2_20 := by
  change (![28, 24, 8, 24] : IV) (1 : I) ≤ 28 ∧ 28 ≤ (![32, 32, 16, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 24, 8, 24] (Function.update ![32, 32, 16, 32] (1 : I) 28) sharpSub26_2_12 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 24, 8, 24] (1 : I) 28) ![32, 32, 16, 32] sharpSub26_2_19
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 16, 32] : IV) (1 : I) 28 = ![32, 28, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_2_12_ok
  · have eq : Function.update (![28, 24, 8, 24] : IV) (1 : I) 28 = ![28, 28, 8, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_2_19_ok

def sharpSub26_2_21 : GridTree := .split 0 28 sharpLeaf26_441 sharpSub26_2_20
theorem sharpSub26_2_21_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 8, 24] ![32, 32, 16, 32] sharpSub26_2_21 := by
  change (![24, 24, 8, 24] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 32, 16, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 8, 24] (Function.update ![32, 32, 16, 32] (0 : I) 28) sharpLeaf26_441 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 8, 24] (0 : I) 28) ![32, 32, 16, 32] sharpSub26_2_20
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 16, 32] : IV) (0 : I) 28 = ![28, 32, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_441_ok
  · have eq : Function.update (![24, 24, 8, 24] : IV) (0 : I) 28 = ![28, 24, 8, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_2_20_ok

def sharpSub26_2_22 : GridTree := .split 3 24 sharpLeaf26_442 sharpSub26_2_21
theorem sharpSub26_2_22_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 8, 16] ![32, 32, 16, 32] sharpSub26_2_22 := by
  change (![24, 24, 8, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 16, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 8, 16] (Function.update ![32, 32, 16, 32] (3 : I) 24) sharpLeaf26_442 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 8, 16] (3 : I) 24) ![32, 32, 16, 32] sharpSub26_2_21
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 16, 32] : IV) (3 : I) 24 = ![32, 32, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_442_ok
  · have eq : Function.update (![24, 24, 8, 16] : IV) (3 : I) 24 = ![24, 24, 8, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_2_21_ok

def sharpSub26_2_23 : GridTree := .split 2 8 sharpLeaf26_443 sharpSub26_2_22
theorem sharpSub26_2_23_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 0, 16] ![32, 32, 16, 32] sharpSub26_2_23 := by
  change (![24, 24, 0, 16] : IV) (2 : I) ≤ 8 ∧ 8 ≤ (![32, 32, 16, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 0, 16] (Function.update ![32, 32, 16, 32] (2 : I) 8) sharpLeaf26_443 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 0, 16] (2 : I) 8) ![32, 32, 16, 32] sharpSub26_2_22
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 16, 32] : IV) (2 : I) 8 = ![32, 32, 8, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_443_ok
  · have eq : Function.update (![24, 24, 0, 16] : IV) (2 : I) 8 = ![24, 24, 8, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_2_22_ok

def sharpSub26_2_24 : GridTree := .split 1 24 sharpLeaf26_444 sharpSub26_2_23
theorem sharpSub26_2_24_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 0, 16] ![32, 32, 16, 32] sharpSub26_2_24 := by
  change (![24, 16, 0, 16] : IV) (1 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 16, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 0, 16] (Function.update ![32, 32, 16, 32] (1 : I) 24) sharpLeaf26_444 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 0, 16] (1 : I) 24) ![32, 32, 16, 32] sharpSub26_2_23
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 16, 32] : IV) (1 : I) 24 = ![32, 24, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_444_ok
  · have eq : Function.update (![24, 16, 0, 16] : IV) (1 : I) 24 = ![24, 24, 0, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_2_23_ok

def sharpSub26_2_25 : GridTree := .split 0 24 sharpLeaf26_445 sharpSub26_2_24
theorem sharpSub26_2_25_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 0, 16] ![32, 32, 16, 32] sharpSub26_2_25 := by
  change (![16, 16, 0, 16] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 16, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 16, 0, 16] (Function.update ![32, 32, 16, 32] (0 : I) 24) sharpLeaf26_445 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 16, 0, 16] (0 : I) 24) ![32, 32, 16, 32] sharpSub26_2_24
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 16, 32] : IV) (0 : I) 24 = ![24, 32, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_445_ok
  · have eq : Function.update (![16, 16, 0, 16] : IV) (0 : I) 24 = ![24, 16, 0, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_2_24_ok

def sharpSub26_2_26 : GridTree := .split 3 16 sharpLeaf26_446 sharpSub26_2_25
theorem sharpSub26_2_26_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 0, 0] ![32, 32, 16, 32] sharpSub26_2_26 := by
  change (![16, 16, 0, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 16, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 16, 0, 0] (Function.update ![32, 32, 16, 32] (3 : I) 16) sharpLeaf26_446 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 16, 0, 0] (3 : I) 16) ![32, 32, 16, 32] sharpSub26_2_25
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 16, 32] : IV) (3 : I) 16 = ![32, 32, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_446_ok
  · have eq : Function.update (![16, 16, 0, 0] : IV) (3 : I) 16 = ![16, 16, 0, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_2_25_ok

end MathProofs.ConcaveCoverage.Box
