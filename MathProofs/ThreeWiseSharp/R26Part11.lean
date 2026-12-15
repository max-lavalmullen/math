import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_350 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_350_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 16, 24] ![30, 28, 20, 28] sharpLeaf26_350 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 24, 16, 24] ![30, 28, 20, 28] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_349 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_349_ok : tree19 sharpRay26 (1 : ℤ) ![30, 24, 16, 24] ![32, 28, 20, 28] sharpLeaf26_349 := by
  change leaf19 sharpRay26 (1 : ℤ) ![30, 24, 16, 24] ![32, 28, 20, 28] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_11_2 : GridTree := .split 0 30 sharpLeaf26_350 sharpLeaf26_349
theorem sharpSub26_11_2_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 16, 24] ![32, 28, 20, 28] sharpSub26_11_2 := by
  change (![28, 24, 16, 24] : IV) (0 : I) ≤ 30 ∧ 30 ≤ (![32, 28, 20, 28] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 24, 16, 24] (Function.update ![32, 28, 20, 28] (0 : I) 30) sharpLeaf26_350 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 24, 16, 24] (0 : I) 30) ![32, 28, 20, 28] sharpLeaf26_349
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 28, 20, 28] : IV) (0 : I) 30 = ![30, 28, 20, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_350_ok
  · have eq : Function.update (![28, 24, 16, 24] : IV) (0 : I) 30 = ![30, 24, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_349_ok

def sharpLeaf26_348 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_348_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 16, 28] ![32, 28, 20, 32] sharpLeaf26_348 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 24, 16, 28] ![32, 28, 20, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_11_4 : GridTree := .split 3 28 sharpSub26_11_2 sharpLeaf26_348
theorem sharpSub26_11_4_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 16, 24] ![32, 28, 20, 32] sharpSub26_11_4 := by
  change (![28, 24, 16, 24] : IV) (3 : I) ≤ 28 ∧ 28 ≤ (![32, 28, 20, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 24, 16, 24] (Function.update ![32, 28, 20, 32] (3 : I) 28) sharpSub26_11_2 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 24, 16, 24] (3 : I) 28) ![32, 28, 20, 32] sharpLeaf26_348
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 28, 20, 32] : IV) (3 : I) 28 = ![32, 28, 20, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_11_2_ok
  · have eq : Function.update (![28, 24, 16, 24] : IV) (3 : I) 28 = ![28, 24, 16, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_348_ok

def sharpLeaf26_347 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_347_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 20, 24] ![32, 28, 24, 32] sharpLeaf26_347 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 24, 20, 24] ![32, 28, 24, 32] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_11_6 : GridTree := .split 2 20 sharpSub26_11_4 sharpLeaf26_347
theorem sharpSub26_11_6_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 16, 24] ![32, 28, 24, 32] sharpSub26_11_6 := by
  change (![28, 24, 16, 24] : IV) (2 : I) ≤ 20 ∧ 20 ≤ (![32, 28, 24, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 24, 16, 24] (Function.update ![32, 28, 24, 32] (2 : I) 20) sharpSub26_11_4 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 24, 16, 24] (2 : I) 20) ![32, 28, 24, 32] sharpLeaf26_347
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 28, 24, 32] : IV) (2 : I) 20 = ![32, 28, 20, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_11_4_ok
  · have eq : Function.update (![28, 24, 16, 24] : IV) (2 : I) 20 = ![28, 24, 20, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_347_ok

def sharpLeaf26_346 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_346_ok : tree19 sharpRay26 (1 : ℤ) ![28, 28, 16, 24] ![32, 32, 24, 32] sharpLeaf26_346 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 28, 16, 24] ![32, 32, 24, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_11_8 : GridTree := .split 1 28 sharpSub26_11_6 sharpLeaf26_346
theorem sharpSub26_11_8_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 16, 24] ![32, 32, 24, 32] sharpSub26_11_8 := by
  change (![28, 24, 16, 24] : IV) (1 : I) ≤ 28 ∧ 28 ≤ (![32, 32, 24, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 24, 16, 24] (Function.update ![32, 32, 24, 32] (1 : I) 28) sharpSub26_11_6 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 24, 16, 24] (1 : I) 28) ![32, 32, 24, 32] sharpLeaf26_346
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 24, 32] : IV) (1 : I) 28 = ![32, 28, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_11_6_ok
  · have eq : Function.update (![28, 24, 16, 24] : IV) (1 : I) 28 = ![28, 28, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_346_ok

end MathProofs.ConcaveCoverage.Box
