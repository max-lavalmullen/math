import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_397 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_397_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 24, 16] ![28, 24, 32, 24] sharpLeaf26_397 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 16, 24, 16] ![28, 24, 32, 24] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_396 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_396_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 24, 16] ![32, 20, 28, 24] sharpLeaf26_396 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 16, 24, 16] ![32, 20, 28, 24] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_395 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_395_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 28, 16] ![32, 20, 32, 20] sharpLeaf26_395 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 16, 28, 16] ![32, 20, 32, 20] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_394 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_394_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 28, 20] ![30, 20, 32, 24] sharpLeaf26_394 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 16, 28, 20] ![30, 20, 32, 24] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_393 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_393_ok : tree19 sharpRay26 (1 : ℤ) ![30, 16, 28, 20] ![32, 20, 32, 24] sharpLeaf26_393 := by
  change leaf19 sharpRay26 (1 : ℤ) ![30, 16, 28, 20] ![32, 20, 32, 24] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_6_5 : GridTree := .split 0 30 sharpLeaf26_394 sharpLeaf26_393
theorem sharpSub26_6_5_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 28, 20] ![32, 20, 32, 24] sharpSub26_6_5 := by
  change (![28, 16, 28, 20] : IV) (0 : I) ≤ 30 ∧ 30 ≤ (![32, 20, 32, 24] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 16, 28, 20] (Function.update ![32, 20, 32, 24] (0 : I) 30) sharpLeaf26_394 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 16, 28, 20] (0 : I) 30) ![32, 20, 32, 24] sharpLeaf26_393
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 20, 32, 24] : IV) (0 : I) 30 = ![30, 20, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_394_ok
  · have eq : Function.update (![28, 16, 28, 20] : IV) (0 : I) 30 = ![30, 16, 28, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_393_ok

def sharpSub26_6_6 : GridTree := .split 3 20 sharpLeaf26_395 sharpSub26_6_5
theorem sharpSub26_6_6_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 28, 16] ![32, 20, 32, 24] sharpSub26_6_6 := by
  change (![28, 16, 28, 16] : IV) (3 : I) ≤ 20 ∧ 20 ≤ (![32, 20, 32, 24] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 16, 28, 16] (Function.update ![32, 20, 32, 24] (3 : I) 20) sharpLeaf26_395 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 16, 28, 16] (3 : I) 20) ![32, 20, 32, 24] sharpSub26_6_5
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 20, 32, 24] : IV) (3 : I) 20 = ![32, 20, 32, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_395_ok
  · have eq : Function.update (![28, 16, 28, 16] : IV) (3 : I) 20 = ![28, 16, 28, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_6_5_ok

def sharpSub26_6_7 : GridTree := .split 2 28 sharpLeaf26_396 sharpSub26_6_6
theorem sharpSub26_6_7_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 24, 16] ![32, 20, 32, 24] sharpSub26_6_7 := by
  change (![28, 16, 24, 16] : IV) (2 : I) ≤ 28 ∧ 28 ≤ (![32, 20, 32, 24] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 16, 24, 16] (Function.update ![32, 20, 32, 24] (2 : I) 28) sharpLeaf26_396 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 16, 24, 16] (2 : I) 28) ![32, 20, 32, 24] sharpSub26_6_6
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 20, 32, 24] : IV) (2 : I) 28 = ![32, 20, 28, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_396_ok
  · have eq : Function.update (![28, 16, 24, 16] : IV) (2 : I) 28 = ![28, 16, 28, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_6_6_ok

def sharpLeaf26_392 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_392_ok : tree19 sharpRay26 (1 : ℤ) ![28, 20, 24, 16] ![32, 24, 28, 20] sharpLeaf26_392 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 20, 24, 16] ![32, 24, 28, 20] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_391 : GridTree := .leaf (some (15 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_391_ok : tree19 sharpRay26 (1 : ℤ) ![28, 20, 24, 20] ![30, 24, 28, 24] sharpLeaf26_391 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 20, 24, 20] ![30, 24, 28, 24] (some (15 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_390 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_390_ok : tree19 sharpRay26 (1 : ℤ) ![30, 20, 24, 20] ![32, 24, 28, 24] sharpLeaf26_390 := by
  change leaf19 sharpRay26 (1 : ℤ) ![30, 20, 24, 20] ![32, 24, 28, 24] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_6_11 : GridTree := .split 0 30 sharpLeaf26_391 sharpLeaf26_390
theorem sharpSub26_6_11_ok : tree19 sharpRay26 (1 : ℤ) ![28, 20, 24, 20] ![32, 24, 28, 24] sharpSub26_6_11 := by
  change (![28, 20, 24, 20] : IV) (0 : I) ≤ 30 ∧ 30 ≤ (![32, 24, 28, 24] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 20, 24, 20] (Function.update ![32, 24, 28, 24] (0 : I) 30) sharpLeaf26_391 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 20, 24, 20] (0 : I) 30) ![32, 24, 28, 24] sharpLeaf26_390
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 28, 24] : IV) (0 : I) 30 = ![30, 24, 28, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_391_ok
  · have eq : Function.update (![28, 20, 24, 20] : IV) (0 : I) 30 = ![30, 20, 24, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_390_ok

def sharpSub26_6_12 : GridTree := .split 3 20 sharpLeaf26_392 sharpSub26_6_11
theorem sharpSub26_6_12_ok : tree19 sharpRay26 (1 : ℤ) ![28, 20, 24, 16] ![32, 24, 28, 24] sharpSub26_6_12 := by
  change (![28, 20, 24, 16] : IV) (3 : I) ≤ 20 ∧ 20 ≤ (![32, 24, 28, 24] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 20, 24, 16] (Function.update ![32, 24, 28, 24] (3 : I) 20) sharpLeaf26_392 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 20, 24, 16] (3 : I) 20) ![32, 24, 28, 24] sharpSub26_6_11
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 28, 24] : IV) (3 : I) 20 = ![32, 24, 28, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_392_ok
  · have eq : Function.update (![28, 20, 24, 16] : IV) (3 : I) 20 = ![28, 20, 24, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_6_11_ok

def sharpLeaf26_389 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_389_ok : tree19 sharpRay26 (1 : ℤ) ![28, 20, 28, 16] ![30, 24, 32, 20] sharpLeaf26_389 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 20, 28, 16] ![30, 24, 32, 20] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_388 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_388_ok : tree19 sharpRay26 (1 : ℤ) ![30, 20, 28, 16] ![32, 24, 32, 20] sharpLeaf26_388 := by
  change leaf19 sharpRay26 (1 : ℤ) ![30, 20, 28, 16] ![32, 24, 32, 20] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_6_15 : GridTree := .split 0 30 sharpLeaf26_389 sharpLeaf26_388
theorem sharpSub26_6_15_ok : tree19 sharpRay26 (1 : ℤ) ![28, 20, 28, 16] ![32, 24, 32, 20] sharpSub26_6_15 := by
  change (![28, 20, 28, 16] : IV) (0 : I) ≤ 30 ∧ 30 ≤ (![32, 24, 32, 20] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 20, 28, 16] (Function.update ![32, 24, 32, 20] (0 : I) 30) sharpLeaf26_389 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 20, 28, 16] (0 : I) 30) ![32, 24, 32, 20] sharpLeaf26_388
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 32, 20] : IV) (0 : I) 30 = ![30, 24, 32, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_389_ok
  · have eq : Function.update (![28, 20, 28, 16] : IV) (0 : I) 30 = ![30, 20, 28, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_388_ok

def sharpLeaf26_387 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_387_ok : tree19 sharpRay26 (1 : ℤ) ![28, 20, 28, 20] ![32, 24, 32, 24] sharpLeaf26_387 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 20, 28, 20] ![32, 24, 32, 24] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_6_17 : GridTree := .split 3 20 sharpSub26_6_15 sharpLeaf26_387
theorem sharpSub26_6_17_ok : tree19 sharpRay26 (1 : ℤ) ![28, 20, 28, 16] ![32, 24, 32, 24] sharpSub26_6_17 := by
  change (![28, 20, 28, 16] : IV) (3 : I) ≤ 20 ∧ 20 ≤ (![32, 24, 32, 24] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 20, 28, 16] (Function.update ![32, 24, 32, 24] (3 : I) 20) sharpSub26_6_15 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 20, 28, 16] (3 : I) 20) ![32, 24, 32, 24] sharpLeaf26_387
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 32, 24] : IV) (3 : I) 20 = ![32, 24, 32, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_6_15_ok
  · have eq : Function.update (![28, 20, 28, 16] : IV) (3 : I) 20 = ![28, 20, 28, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_387_ok

def sharpSub26_6_18 : GridTree := .split 2 28 sharpSub26_6_12 sharpSub26_6_17
theorem sharpSub26_6_18_ok : tree19 sharpRay26 (1 : ℤ) ![28, 20, 24, 16] ![32, 24, 32, 24] sharpSub26_6_18 := by
  change (![28, 20, 24, 16] : IV) (2 : I) ≤ 28 ∧ 28 ≤ (![32, 24, 32, 24] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 20, 24, 16] (Function.update ![32, 24, 32, 24] (2 : I) 28) sharpSub26_6_12 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 20, 24, 16] (2 : I) 28) ![32, 24, 32, 24] sharpSub26_6_17
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 32, 24] : IV) (2 : I) 28 = ![32, 24, 28, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_6_12_ok
  · have eq : Function.update (![28, 20, 24, 16] : IV) (2 : I) 28 = ![28, 20, 28, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_6_17_ok

def sharpSub26_6_19 : GridTree := .split 1 20 sharpSub26_6_7 sharpSub26_6_18
theorem sharpSub26_6_19_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 24, 16] ![32, 24, 32, 24] sharpSub26_6_19 := by
  change (![28, 16, 24, 16] : IV) (1 : I) ≤ 20 ∧ 20 ≤ (![32, 24, 32, 24] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 16, 24, 16] (Function.update ![32, 24, 32, 24] (1 : I) 20) sharpSub26_6_7 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 16, 24, 16] (1 : I) 20) ![32, 24, 32, 24] sharpSub26_6_18
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 32, 24] : IV) (1 : I) 20 = ![32, 20, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_6_7_ok
  · have eq : Function.update (![28, 16, 24, 16] : IV) (1 : I) 20 = ![28, 20, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_6_18_ok

def sharpSub26_6_20 : GridTree := .split 0 28 sharpLeaf26_397 sharpSub26_6_19
theorem sharpSub26_6_20_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 24, 16] ![32, 24, 32, 24] sharpSub26_6_20 := by
  change (![24, 16, 24, 16] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 24, 32, 24] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 24, 16] (Function.update ![32, 24, 32, 24] (0 : I) 28) sharpLeaf26_397 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 24, 16] (0 : I) 28) ![32, 24, 32, 24] sharpSub26_6_19
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 32, 24] : IV) (0 : I) 28 = ![28, 24, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_397_ok
  · have eq : Function.update (![24, 16, 24, 16] : IV) (0 : I) 28 = ![28, 16, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_6_19_ok

end MathProofs.ConcaveCoverage.Box
