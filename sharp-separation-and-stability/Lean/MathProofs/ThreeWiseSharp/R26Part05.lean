import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_409 : GridTree := .leaf (some (15 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_409_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 16, 16] ![32, 24, 24, 24] sharpLeaf26_409 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 16, 16, 16] ![32, 24, 24, 24] (some (15 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_408 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_408_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 16, 24] ![28, 24, 24, 32] sharpLeaf26_408 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 16, 16, 24] ![28, 24, 24, 32] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_407 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_407_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 16, 24] ![32, 20, 20, 32] sharpLeaf26_407 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 16, 16, 24] ![32, 20, 20, 32] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_406 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_406_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 20, 24] ![32, 20, 24, 28] sharpLeaf26_406 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 16, 20, 24] ![32, 20, 24, 28] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_405 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_405_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 20, 28] ![30, 20, 24, 32] sharpLeaf26_405 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 16, 20, 28] ![30, 20, 24, 32] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_404 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_404_ok : tree19 sharpRay26 (1 : ℤ) ![30, 16, 20, 28] ![32, 20, 24, 32] sharpLeaf26_404 := by
  change leaf19 sharpRay26 (1 : ℤ) ![30, 16, 20, 28] ![32, 20, 24, 32] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_5_6 : GridTree := .split 0 30 sharpLeaf26_405 sharpLeaf26_404
theorem sharpSub26_5_6_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 20, 28] ![32, 20, 24, 32] sharpSub26_5_6 := by
  change (![28, 16, 20, 28] : IV) (0 : I) ≤ 30 ∧ 30 ≤ (![32, 20, 24, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 16, 20, 28] (Function.update ![32, 20, 24, 32] (0 : I) 30) sharpLeaf26_405 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 16, 20, 28] (0 : I) 30) ![32, 20, 24, 32] sharpLeaf26_404
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 20, 24, 32] : IV) (0 : I) 30 = ![30, 20, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_405_ok
  · have eq : Function.update (![28, 16, 20, 28] : IV) (0 : I) 30 = ![30, 16, 20, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_404_ok

def sharpSub26_5_7 : GridTree := .split 3 28 sharpLeaf26_406 sharpSub26_5_6
theorem sharpSub26_5_7_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 20, 24] ![32, 20, 24, 32] sharpSub26_5_7 := by
  change (![28, 16, 20, 24] : IV) (3 : I) ≤ 28 ∧ 28 ≤ (![32, 20, 24, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 16, 20, 24] (Function.update ![32, 20, 24, 32] (3 : I) 28) sharpLeaf26_406 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 16, 20, 24] (3 : I) 28) ![32, 20, 24, 32] sharpSub26_5_6
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 20, 24, 32] : IV) (3 : I) 28 = ![32, 20, 24, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_406_ok
  · have eq : Function.update (![28, 16, 20, 24] : IV) (3 : I) 28 = ![28, 16, 20, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_5_6_ok

def sharpSub26_5_8 : GridTree := .split 2 20 sharpLeaf26_407 sharpSub26_5_7
theorem sharpSub26_5_8_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 16, 24] ![32, 20, 24, 32] sharpSub26_5_8 := by
  change (![28, 16, 16, 24] : IV) (2 : I) ≤ 20 ∧ 20 ≤ (![32, 20, 24, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 16, 16, 24] (Function.update ![32, 20, 24, 32] (2 : I) 20) sharpLeaf26_407 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 16, 16, 24] (2 : I) 20) ![32, 20, 24, 32] sharpSub26_5_7
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 20, 24, 32] : IV) (2 : I) 20 = ![32, 20, 20, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_407_ok
  · have eq : Function.update (![28, 16, 16, 24] : IV) (2 : I) 20 = ![28, 16, 20, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_5_7_ok

def sharpLeaf26_403 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_403_ok : tree19 sharpRay26 (1 : ℤ) ![28, 20, 16, 24] ![32, 24, 20, 28] sharpLeaf26_403 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 20, 16, 24] ![32, 24, 20, 28] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_402 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_402_ok : tree19 sharpRay26 (1 : ℤ) ![28, 20, 16, 28] ![30, 24, 20, 32] sharpLeaf26_402 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 20, 16, 28] ![30, 24, 20, 32] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_401 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_401_ok : tree19 sharpRay26 (1 : ℤ) ![30, 20, 16, 28] ![32, 24, 20, 32] sharpLeaf26_401 := by
  change leaf19 sharpRay26 (1 : ℤ) ![30, 20, 16, 28] ![32, 24, 20, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_5_12 : GridTree := .split 0 30 sharpLeaf26_402 sharpLeaf26_401
theorem sharpSub26_5_12_ok : tree19 sharpRay26 (1 : ℤ) ![28, 20, 16, 28] ![32, 24, 20, 32] sharpSub26_5_12 := by
  change (![28, 20, 16, 28] : IV) (0 : I) ≤ 30 ∧ 30 ≤ (![32, 24, 20, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 20, 16, 28] (Function.update ![32, 24, 20, 32] (0 : I) 30) sharpLeaf26_402 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 20, 16, 28] (0 : I) 30) ![32, 24, 20, 32] sharpLeaf26_401
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 20, 32] : IV) (0 : I) 30 = ![30, 24, 20, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_402_ok
  · have eq : Function.update (![28, 20, 16, 28] : IV) (0 : I) 30 = ![30, 20, 16, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_401_ok

def sharpSub26_5_13 : GridTree := .split 3 28 sharpLeaf26_403 sharpSub26_5_12
theorem sharpSub26_5_13_ok : tree19 sharpRay26 (1 : ℤ) ![28, 20, 16, 24] ![32, 24, 20, 32] sharpSub26_5_13 := by
  change (![28, 20, 16, 24] : IV) (3 : I) ≤ 28 ∧ 28 ≤ (![32, 24, 20, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 20, 16, 24] (Function.update ![32, 24, 20, 32] (3 : I) 28) sharpLeaf26_403 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 20, 16, 24] (3 : I) 28) ![32, 24, 20, 32] sharpSub26_5_12
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 20, 32] : IV) (3 : I) 28 = ![32, 24, 20, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_403_ok
  · have eq : Function.update (![28, 20, 16, 24] : IV) (3 : I) 28 = ![28, 20, 16, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_5_12_ok

def sharpLeaf26_400 : GridTree := .leaf (some (15 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_400_ok : tree19 sharpRay26 (1 : ℤ) ![28, 20, 20, 24] ![30, 24, 24, 28] sharpLeaf26_400 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 20, 20, 24] ![30, 24, 24, 28] (some (15 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_399 : GridTree := .leaf (some (6 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_399_ok : tree19 sharpRay26 (1 : ℤ) ![30, 20, 20, 24] ![32, 24, 24, 28] sharpLeaf26_399 := by
  change leaf19 sharpRay26 (1 : ℤ) ![30, 20, 20, 24] ![32, 24, 24, 28] (some (6 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_5_16 : GridTree := .split 0 30 sharpLeaf26_400 sharpLeaf26_399
theorem sharpSub26_5_16_ok : tree19 sharpRay26 (1 : ℤ) ![28, 20, 20, 24] ![32, 24, 24, 28] sharpSub26_5_16 := by
  change (![28, 20, 20, 24] : IV) (0 : I) ≤ 30 ∧ 30 ≤ (![32, 24, 24, 28] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 20, 20, 24] (Function.update ![32, 24, 24, 28] (0 : I) 30) sharpLeaf26_400 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 20, 20, 24] (0 : I) 30) ![32, 24, 24, 28] sharpLeaf26_399
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 24, 28] : IV) (0 : I) 30 = ![30, 24, 24, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_400_ok
  · have eq : Function.update (![28, 20, 20, 24] : IV) (0 : I) 30 = ![30, 20, 20, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_399_ok

def sharpLeaf26_398 : GridTree := .leaf (some (6 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_398_ok : tree19 sharpRay26 (1 : ℤ) ![28, 20, 20, 28] ![32, 24, 24, 32] sharpLeaf26_398 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 20, 20, 28] ![32, 24, 24, 32] (some (6 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_5_18 : GridTree := .split 3 28 sharpSub26_5_16 sharpLeaf26_398
theorem sharpSub26_5_18_ok : tree19 sharpRay26 (1 : ℤ) ![28, 20, 20, 24] ![32, 24, 24, 32] sharpSub26_5_18 := by
  change (![28, 20, 20, 24] : IV) (3 : I) ≤ 28 ∧ 28 ≤ (![32, 24, 24, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 20, 20, 24] (Function.update ![32, 24, 24, 32] (3 : I) 28) sharpSub26_5_16 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 20, 20, 24] (3 : I) 28) ![32, 24, 24, 32] sharpLeaf26_398
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 24, 32] : IV) (3 : I) 28 = ![32, 24, 24, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_5_16_ok
  · have eq : Function.update (![28, 20, 20, 24] : IV) (3 : I) 28 = ![28, 20, 20, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_398_ok

def sharpSub26_5_19 : GridTree := .split 2 20 sharpSub26_5_13 sharpSub26_5_18
theorem sharpSub26_5_19_ok : tree19 sharpRay26 (1 : ℤ) ![28, 20, 16, 24] ![32, 24, 24, 32] sharpSub26_5_19 := by
  change (![28, 20, 16, 24] : IV) (2 : I) ≤ 20 ∧ 20 ≤ (![32, 24, 24, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 20, 16, 24] (Function.update ![32, 24, 24, 32] (2 : I) 20) sharpSub26_5_13 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 20, 16, 24] (2 : I) 20) ![32, 24, 24, 32] sharpSub26_5_18
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 24, 32] : IV) (2 : I) 20 = ![32, 24, 20, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_5_13_ok
  · have eq : Function.update (![28, 20, 16, 24] : IV) (2 : I) 20 = ![28, 20, 20, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_5_18_ok

def sharpSub26_5_20 : GridTree := .split 1 20 sharpSub26_5_8 sharpSub26_5_19
theorem sharpSub26_5_20_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 16, 24] ![32, 24, 24, 32] sharpSub26_5_20 := by
  change (![28, 16, 16, 24] : IV) (1 : I) ≤ 20 ∧ 20 ≤ (![32, 24, 24, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 16, 16, 24] (Function.update ![32, 24, 24, 32] (1 : I) 20) sharpSub26_5_8 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 16, 16, 24] (1 : I) 20) ![32, 24, 24, 32] sharpSub26_5_19
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 24, 32] : IV) (1 : I) 20 = ![32, 20, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_5_8_ok
  · have eq : Function.update (![28, 16, 16, 24] : IV) (1 : I) 20 = ![28, 20, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_5_19_ok

def sharpSub26_5_21 : GridTree := .split 0 28 sharpLeaf26_408 sharpSub26_5_20
theorem sharpSub26_5_21_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 16, 24] ![32, 24, 24, 32] sharpSub26_5_21 := by
  change (![24, 16, 16, 24] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 24, 24, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 16, 24] (Function.update ![32, 24, 24, 32] (0 : I) 28) sharpLeaf26_408 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 16, 24] (0 : I) 28) ![32, 24, 24, 32] sharpSub26_5_20
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 24, 32] : IV) (0 : I) 28 = ![28, 24, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_408_ok
  · have eq : Function.update (![24, 16, 16, 24] : IV) (0 : I) 28 = ![28, 16, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_5_20_ok

def sharpSub26_5_22 : GridTree := .split 3 24 sharpLeaf26_409 sharpSub26_5_21
theorem sharpSub26_5_22_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 16, 16] ![32, 24, 24, 32] sharpSub26_5_22 := by
  change (![24, 16, 16, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![32, 24, 24, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 16, 16] (Function.update ![32, 24, 24, 32] (3 : I) 24) sharpLeaf26_409 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 16, 16] (3 : I) 24) ![32, 24, 24, 32] sharpSub26_5_21
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 24, 32] : IV) (3 : I) 24 = ![32, 24, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_409_ok
  · have eq : Function.update (![24, 16, 16, 16] : IV) (3 : I) 24 = ![24, 16, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_5_21_ok

end MathProofs.ConcaveCoverage.Box
