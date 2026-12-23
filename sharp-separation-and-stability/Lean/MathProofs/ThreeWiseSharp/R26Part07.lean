import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_386 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_386_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 24, 24] ![28, 20, 28, 32] sharpLeaf26_386 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 16, 24, 24] ![28, 20, 28, 32] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_385 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_385_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 28, 24] ![28, 20, 32, 28] sharpLeaf26_385 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 16, 28, 24] ![28, 20, 32, 28] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_384 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_384_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 28, 28] ![26, 20, 32, 32] sharpLeaf26_384 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 16, 28, 28] ![26, 20, 32, 32] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_383 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_383_ok : tree19 sharpRay26 (1 : ℤ) ![26, 16, 28, 28] ![28, 20, 32, 32] sharpLeaf26_383 := by
  change leaf19 sharpRay26 (1 : ℤ) ![26, 16, 28, 28] ![28, 20, 32, 32] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_7_4 : GridTree := .split 0 26 sharpLeaf26_384 sharpLeaf26_383
theorem sharpSub26_7_4_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 28, 28] ![28, 20, 32, 32] sharpSub26_7_4 := by
  change (![24, 16, 28, 28] : IV) (0 : I) ≤ 26 ∧ 26 ≤ (![28, 20, 32, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 28, 28] (Function.update ![28, 20, 32, 32] (0 : I) 26) sharpLeaf26_384 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 28, 28] (0 : I) 26) ![28, 20, 32, 32] sharpLeaf26_383
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 20, 32, 32] : IV) (0 : I) 26 = ![26, 20, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_384_ok
  · have eq : Function.update (![24, 16, 28, 28] : IV) (0 : I) 26 = ![26, 16, 28, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_383_ok

def sharpSub26_7_5 : GridTree := .split 3 28 sharpLeaf26_385 sharpSub26_7_4
theorem sharpSub26_7_5_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 28, 24] ![28, 20, 32, 32] sharpSub26_7_5 := by
  change (![24, 16, 28, 24] : IV) (3 : I) ≤ 28 ∧ 28 ≤ (![28, 20, 32, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 28, 24] (Function.update ![28, 20, 32, 32] (3 : I) 28) sharpLeaf26_385 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 28, 24] (3 : I) 28) ![28, 20, 32, 32] sharpSub26_7_4
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 20, 32, 32] : IV) (3 : I) 28 = ![28, 20, 32, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_385_ok
  · have eq : Function.update (![24, 16, 28, 24] : IV) (3 : I) 28 = ![24, 16, 28, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_7_4_ok

def sharpSub26_7_6 : GridTree := .split 2 28 sharpLeaf26_386 sharpSub26_7_5
theorem sharpSub26_7_6_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 24, 24] ![28, 20, 32, 32] sharpSub26_7_6 := by
  change (![24, 16, 24, 24] : IV) (2 : I) ≤ 28 ∧ 28 ≤ (![28, 20, 32, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 24, 24] (Function.update ![28, 20, 32, 32] (2 : I) 28) sharpLeaf26_386 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 24, 24] (2 : I) 28) ![28, 20, 32, 32] sharpSub26_7_5
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 20, 32, 32] : IV) (2 : I) 28 = ![28, 20, 28, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_386_ok
  · have eq : Function.update (![24, 16, 24, 24] : IV) (2 : I) 28 = ![24, 16, 28, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_7_5_ok

def sharpLeaf26_382 : GridTree := .leaf (some (15 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_382_ok : tree19 sharpRay26 (1 : ℤ) ![24, 20, 24, 24] ![28, 24, 28, 28] sharpLeaf26_382 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 20, 24, 24] ![28, 24, 28, 28] (some (15 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_381 : GridTree := .leaf (some (12 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_381_ok : tree19 sharpRay26 (1 : ℤ) ![24, 20, 24, 28] ![26, 24, 28, 32] sharpLeaf26_381 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 20, 24, 28] ![26, 24, 28, 32] (some (12 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_380 : GridTree := .leaf (some (6 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_380_ok : tree19 sharpRay26 (1 : ℤ) ![26, 20, 24, 28] ![28, 24, 28, 32] sharpLeaf26_380 := by
  change leaf19 sharpRay26 (1 : ℤ) ![26, 20, 24, 28] ![28, 24, 28, 32] (some (6 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_7_10 : GridTree := .split 0 26 sharpLeaf26_381 sharpLeaf26_380
theorem sharpSub26_7_10_ok : tree19 sharpRay26 (1 : ℤ) ![24, 20, 24, 28] ![28, 24, 28, 32] sharpSub26_7_10 := by
  change (![24, 20, 24, 28] : IV) (0 : I) ≤ 26 ∧ 26 ≤ (![28, 24, 28, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 20, 24, 28] (Function.update ![28, 24, 28, 32] (0 : I) 26) sharpLeaf26_381 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 20, 24, 28] (0 : I) 26) ![28, 24, 28, 32] sharpLeaf26_380
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 24, 28, 32] : IV) (0 : I) 26 = ![26, 24, 28, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_381_ok
  · have eq : Function.update (![24, 20, 24, 28] : IV) (0 : I) 26 = ![26, 20, 24, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_380_ok

def sharpSub26_7_11 : GridTree := .split 3 28 sharpLeaf26_382 sharpSub26_7_10
theorem sharpSub26_7_11_ok : tree19 sharpRay26 (1 : ℤ) ![24, 20, 24, 24] ![28, 24, 28, 32] sharpSub26_7_11 := by
  change (![24, 20, 24, 24] : IV) (3 : I) ≤ 28 ∧ 28 ≤ (![28, 24, 28, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 20, 24, 24] (Function.update ![28, 24, 28, 32] (3 : I) 28) sharpLeaf26_382 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 20, 24, 24] (3 : I) 28) ![28, 24, 28, 32] sharpSub26_7_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 24, 28, 32] : IV) (3 : I) 28 = ![28, 24, 28, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_382_ok
  · have eq : Function.update (![24, 20, 24, 24] : IV) (3 : I) 28 = ![24, 20, 24, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_7_10_ok

def sharpLeaf26_379 : GridTree := .leaf (some (12 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_379_ok : tree19 sharpRay26 (1 : ℤ) ![24, 20, 28, 24] ![26, 24, 32, 28] sharpLeaf26_379 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 20, 28, 24] ![26, 24, 32, 28] (some (12 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_378 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_378_ok : tree19 sharpRay26 (1 : ℤ) ![26, 20, 28, 24] ![28, 24, 32, 28] sharpLeaf26_378 := by
  change leaf19 sharpRay26 (1 : ℤ) ![26, 20, 28, 24] ![28, 24, 32, 28] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_7_14 : GridTree := .split 0 26 sharpLeaf26_379 sharpLeaf26_378
theorem sharpSub26_7_14_ok : tree19 sharpRay26 (1 : ℤ) ![24, 20, 28, 24] ![28, 24, 32, 28] sharpSub26_7_14 := by
  change (![24, 20, 28, 24] : IV) (0 : I) ≤ 26 ∧ 26 ≤ (![28, 24, 32, 28] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 20, 28, 24] (Function.update ![28, 24, 32, 28] (0 : I) 26) sharpLeaf26_379 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 20, 28, 24] (0 : I) 26) ![28, 24, 32, 28] sharpLeaf26_378
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 24, 32, 28] : IV) (0 : I) 26 = ![26, 24, 32, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_379_ok
  · have eq : Function.update (![24, 20, 28, 24] : IV) (0 : I) 26 = ![26, 20, 28, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_378_ok

def sharpLeaf26_377 : GridTree := .leaf (some (12 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_377_ok : tree19 sharpRay26 (1 : ℤ) ![24, 20, 28, 28] ![28, 24, 32, 32] sharpLeaf26_377 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 20, 28, 28] ![28, 24, 32, 32] (some (12 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_7_16 : GridTree := .split 3 28 sharpSub26_7_14 sharpLeaf26_377
theorem sharpSub26_7_16_ok : tree19 sharpRay26 (1 : ℤ) ![24, 20, 28, 24] ![28, 24, 32, 32] sharpSub26_7_16 := by
  change (![24, 20, 28, 24] : IV) (3 : I) ≤ 28 ∧ 28 ≤ (![28, 24, 32, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 20, 28, 24] (Function.update ![28, 24, 32, 32] (3 : I) 28) sharpSub26_7_14 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 20, 28, 24] (3 : I) 28) ![28, 24, 32, 32] sharpLeaf26_377
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 24, 32, 32] : IV) (3 : I) 28 = ![28, 24, 32, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_7_14_ok
  · have eq : Function.update (![24, 20, 28, 24] : IV) (3 : I) 28 = ![24, 20, 28, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_377_ok

def sharpSub26_7_17 : GridTree := .split 2 28 sharpSub26_7_11 sharpSub26_7_16
theorem sharpSub26_7_17_ok : tree19 sharpRay26 (1 : ℤ) ![24, 20, 24, 24] ![28, 24, 32, 32] sharpSub26_7_17 := by
  change (![24, 20, 24, 24] : IV) (2 : I) ≤ 28 ∧ 28 ≤ (![28, 24, 32, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 20, 24, 24] (Function.update ![28, 24, 32, 32] (2 : I) 28) sharpSub26_7_11 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 20, 24, 24] (2 : I) 28) ![28, 24, 32, 32] sharpSub26_7_16
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 24, 32, 32] : IV) (2 : I) 28 = ![28, 24, 28, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_7_11_ok
  · have eq : Function.update (![24, 20, 24, 24] : IV) (2 : I) 28 = ![24, 20, 28, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_7_16_ok

def sharpSub26_7_18 : GridTree := .split 1 20 sharpSub26_7_6 sharpSub26_7_17
theorem sharpSub26_7_18_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 24, 24] ![28, 24, 32, 32] sharpSub26_7_18 := by
  change (![24, 16, 24, 24] : IV) (1 : I) ≤ 20 ∧ 20 ≤ (![28, 24, 32, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 24, 24] (Function.update ![28, 24, 32, 32] (1 : I) 20) sharpSub26_7_6 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 24, 24] (1 : I) 20) ![28, 24, 32, 32] sharpSub26_7_17
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 24, 32, 32] : IV) (1 : I) 20 = ![28, 20, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_7_6_ok
  · have eq : Function.update (![24, 16, 24, 24] : IV) (1 : I) 20 = ![24, 20, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_7_17_ok

end MathProofs.ConcaveCoverage.Box
