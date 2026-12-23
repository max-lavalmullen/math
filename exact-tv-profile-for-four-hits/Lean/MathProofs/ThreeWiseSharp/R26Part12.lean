import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_345 : GridTree := .leaf (some (15 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_345_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 24, 16] ![28, 28, 28, 24] sharpLeaf26_345 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 24, 24, 16] ![28, 28, 28, 24] (some (15 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_344 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_344_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 28, 16] ![28, 28, 32, 20] sharpLeaf26_344 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 24, 28, 16] ![28, 28, 32, 20] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_343 : GridTree := .leaf (some (9 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_343_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 28, 20] ![26, 28, 32, 24] sharpLeaf26_343 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 24, 28, 20] ![26, 28, 32, 24] (some (9 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_342 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_342_ok : tree19 sharpRay26 (1 : ℤ) ![26, 24, 28, 20] ![28, 28, 32, 24] sharpLeaf26_342 := by
  change leaf19 sharpRay26 (1 : ℤ) ![26, 24, 28, 20] ![28, 28, 32, 24] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_12_4 : GridTree := .split 0 26 sharpLeaf26_343 sharpLeaf26_342
theorem sharpSub26_12_4_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 28, 20] ![28, 28, 32, 24] sharpSub26_12_4 := by
  change (![24, 24, 28, 20] : IV) (0 : I) ≤ 26 ∧ 26 ≤ (![28, 28, 32, 24] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 28, 20] (Function.update ![28, 28, 32, 24] (0 : I) 26) sharpLeaf26_343 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 28, 20] (0 : I) 26) ![28, 28, 32, 24] sharpLeaf26_342
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 28, 32, 24] : IV) (0 : I) 26 = ![26, 28, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_343_ok
  · have eq : Function.update (![24, 24, 28, 20] : IV) (0 : I) 26 = ![26, 24, 28, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_342_ok

def sharpSub26_12_5 : GridTree := .split 3 20 sharpLeaf26_344 sharpSub26_12_4
theorem sharpSub26_12_5_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 28, 16] ![28, 28, 32, 24] sharpSub26_12_5 := by
  change (![24, 24, 28, 16] : IV) (3 : I) ≤ 20 ∧ 20 ≤ (![28, 28, 32, 24] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 28, 16] (Function.update ![28, 28, 32, 24] (3 : I) 20) sharpLeaf26_344 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 28, 16] (3 : I) 20) ![28, 28, 32, 24] sharpSub26_12_4
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 28, 32, 24] : IV) (3 : I) 20 = ![28, 28, 32, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_344_ok
  · have eq : Function.update (![24, 24, 28, 16] : IV) (3 : I) 20 = ![24, 24, 28, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_12_4_ok

def sharpSub26_12_6 : GridTree := .split 2 28 sharpLeaf26_345 sharpSub26_12_5
theorem sharpSub26_12_6_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 24, 16] ![28, 28, 32, 24] sharpSub26_12_6 := by
  change (![24, 24, 24, 16] : IV) (2 : I) ≤ 28 ∧ 28 ≤ (![28, 28, 32, 24] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 24, 16] (Function.update ![28, 28, 32, 24] (2 : I) 28) sharpLeaf26_345 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 24, 16] (2 : I) 28) ![28, 28, 32, 24] sharpSub26_12_5
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 28, 32, 24] : IV) (2 : I) 28 = ![28, 28, 28, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_345_ok
  · have eq : Function.update (![24, 24, 24, 16] : IV) (2 : I) 28 = ![24, 24, 28, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_12_5_ok

def sharpLeaf26_341 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_341_ok : tree19 sharpRay26 (1 : ℤ) ![24, 28, 24, 16] ![28, 32, 28, 20] sharpLeaf26_341 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 28, 24, 16] ![28, 32, 28, 20] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_340 : GridTree := .leaf (some (9 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_340_ok : tree19 sharpRay26 (1 : ℤ) ![24, 28, 24, 20] ![26, 32, 28, 24] sharpLeaf26_340 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 28, 24, 20] ![26, 32, 28, 24] (some (9 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_339 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_339_ok : tree19 sharpRay26 (1 : ℤ) ![26, 28, 24, 20] ![28, 32, 28, 24] sharpLeaf26_339 := by
  change leaf19 sharpRay26 (1 : ℤ) ![26, 28, 24, 20] ![28, 32, 28, 24] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_12_10 : GridTree := .split 0 26 sharpLeaf26_340 sharpLeaf26_339
theorem sharpSub26_12_10_ok : tree19 sharpRay26 (1 : ℤ) ![24, 28, 24, 20] ![28, 32, 28, 24] sharpSub26_12_10 := by
  change (![24, 28, 24, 20] : IV) (0 : I) ≤ 26 ∧ 26 ≤ (![28, 32, 28, 24] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 28, 24, 20] (Function.update ![28, 32, 28, 24] (0 : I) 26) sharpLeaf26_340 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 28, 24, 20] (0 : I) 26) ![28, 32, 28, 24] sharpLeaf26_339
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 32, 28, 24] : IV) (0 : I) 26 = ![26, 32, 28, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_340_ok
  · have eq : Function.update (![24, 28, 24, 20] : IV) (0 : I) 26 = ![26, 28, 24, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_339_ok

def sharpSub26_12_11 : GridTree := .split 3 20 sharpLeaf26_341 sharpSub26_12_10
theorem sharpSub26_12_11_ok : tree19 sharpRay26 (1 : ℤ) ![24, 28, 24, 16] ![28, 32, 28, 24] sharpSub26_12_11 := by
  change (![24, 28, 24, 16] : IV) (3 : I) ≤ 20 ∧ 20 ≤ (![28, 32, 28, 24] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 28, 24, 16] (Function.update ![28, 32, 28, 24] (3 : I) 20) sharpLeaf26_341 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 28, 24, 16] (3 : I) 20) ![28, 32, 28, 24] sharpSub26_12_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 32, 28, 24] : IV) (3 : I) 20 = ![28, 32, 28, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_341_ok
  · have eq : Function.update (![24, 28, 24, 16] : IV) (3 : I) 20 = ![24, 28, 24, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_12_10_ok

def sharpLeaf26_338 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_338_ok : tree19 sharpRay26 (1 : ℤ) ![24, 28, 28, 16] ![26, 32, 32, 20] sharpLeaf26_338 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 28, 28, 16] ![26, 32, 32, 20] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_337 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_337_ok : tree19 sharpRay26 (1 : ℤ) ![26, 28, 28, 16] ![28, 32, 32, 20] sharpLeaf26_337 := by
  change leaf19 sharpRay26 (1 : ℤ) ![26, 28, 28, 16] ![28, 32, 32, 20] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_12_14 : GridTree := .split 0 26 sharpLeaf26_338 sharpLeaf26_337
theorem sharpSub26_12_14_ok : tree19 sharpRay26 (1 : ℤ) ![24, 28, 28, 16] ![28, 32, 32, 20] sharpSub26_12_14 := by
  change (![24, 28, 28, 16] : IV) (0 : I) ≤ 26 ∧ 26 ≤ (![28, 32, 32, 20] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 28, 28, 16] (Function.update ![28, 32, 32, 20] (0 : I) 26) sharpLeaf26_338 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 28, 28, 16] (0 : I) 26) ![28, 32, 32, 20] sharpLeaf26_337
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 32, 32, 20] : IV) (0 : I) 26 = ![26, 32, 32, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_338_ok
  · have eq : Function.update (![24, 28, 28, 16] : IV) (0 : I) 26 = ![26, 28, 28, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_337_ok

def sharpLeaf26_336 : GridTree := .leaf (some (9 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_336_ok : tree19 sharpRay26 (1 : ℤ) ![24, 28, 28, 20] ![28, 32, 32, 24] sharpLeaf26_336 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 28, 28, 20] ![28, 32, 32, 24] (some (9 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_12_16 : GridTree := .split 3 20 sharpSub26_12_14 sharpLeaf26_336
theorem sharpSub26_12_16_ok : tree19 sharpRay26 (1 : ℤ) ![24, 28, 28, 16] ![28, 32, 32, 24] sharpSub26_12_16 := by
  change (![24, 28, 28, 16] : IV) (3 : I) ≤ 20 ∧ 20 ≤ (![28, 32, 32, 24] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 28, 28, 16] (Function.update ![28, 32, 32, 24] (3 : I) 20) sharpSub26_12_14 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 28, 28, 16] (3 : I) 20) ![28, 32, 32, 24] sharpLeaf26_336
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 32, 32, 24] : IV) (3 : I) 20 = ![28, 32, 32, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_12_14_ok
  · have eq : Function.update (![24, 28, 28, 16] : IV) (3 : I) 20 = ![24, 28, 28, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_336_ok

def sharpSub26_12_17 : GridTree := .split 2 28 sharpSub26_12_11 sharpSub26_12_16
theorem sharpSub26_12_17_ok : tree19 sharpRay26 (1 : ℤ) ![24, 28, 24, 16] ![28, 32, 32, 24] sharpSub26_12_17 := by
  change (![24, 28, 24, 16] : IV) (2 : I) ≤ 28 ∧ 28 ≤ (![28, 32, 32, 24] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 28, 24, 16] (Function.update ![28, 32, 32, 24] (2 : I) 28) sharpSub26_12_11 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 28, 24, 16] (2 : I) 28) ![28, 32, 32, 24] sharpSub26_12_16
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 32, 32, 24] : IV) (2 : I) 28 = ![28, 32, 28, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_12_11_ok
  · have eq : Function.update (![24, 28, 24, 16] : IV) (2 : I) 28 = ![24, 28, 28, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_12_16_ok

def sharpSub26_12_18 : GridTree := .split 1 28 sharpSub26_12_6 sharpSub26_12_17
theorem sharpSub26_12_18_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 24, 16] ![28, 32, 32, 24] sharpSub26_12_18 := by
  change (![24, 24, 24, 16] : IV) (1 : I) ≤ 28 ∧ 28 ≤ (![28, 32, 32, 24] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 24, 16] (Function.update ![28, 32, 32, 24] (1 : I) 28) sharpSub26_12_6 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 24, 16] (1 : I) 28) ![28, 32, 32, 24] sharpSub26_12_17
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 32, 32, 24] : IV) (1 : I) 28 = ![28, 28, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_12_6_ok
  · have eq : Function.update (![24, 24, 24, 16] : IV) (1 : I) 28 = ![24, 28, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_12_17_ok

end MathProofs.ConcaveCoverage.Box
