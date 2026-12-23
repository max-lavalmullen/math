import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_376 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_376_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 24, 24] ![30, 20, 28, 28] sharpLeaf26_376 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 16, 24, 24] ![30, 20, 28, 28] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_375 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_375_ok : tree19 sharpRay26 (1 : ℤ) ![30, 16, 24, 24] ![32, 20, 28, 28] sharpLeaf26_375 := by
  change leaf19 sharpRay26 (1 : ℤ) ![30, 16, 24, 24] ![32, 20, 28, 28] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_8_2 : GridTree := .split 0 30 sharpLeaf26_376 sharpLeaf26_375
theorem sharpSub26_8_2_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 24, 24] ![32, 20, 28, 28] sharpSub26_8_2 := by
  change (![28, 16, 24, 24] : IV) (0 : I) ≤ 30 ∧ 30 ≤ (![32, 20, 28, 28] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 16, 24, 24] (Function.update ![32, 20, 28, 28] (0 : I) 30) sharpLeaf26_376 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 16, 24, 24] (0 : I) 30) ![32, 20, 28, 28] sharpLeaf26_375
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 20, 28, 28] : IV) (0 : I) 30 = ![30, 20, 28, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_376_ok
  · have eq : Function.update (![28, 16, 24, 24] : IV) (0 : I) 30 = ![30, 16, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_375_ok

def sharpLeaf26_374 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_374_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 24, 28] ![32, 20, 28, 32] sharpLeaf26_374 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 16, 24, 28] ![32, 20, 28, 32] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_8_4 : GridTree := .split 3 28 sharpSub26_8_2 sharpLeaf26_374
theorem sharpSub26_8_4_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 24, 24] ![32, 20, 28, 32] sharpSub26_8_4 := by
  change (![28, 16, 24, 24] : IV) (3 : I) ≤ 28 ∧ 28 ≤ (![32, 20, 28, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 16, 24, 24] (Function.update ![32, 20, 28, 32] (3 : I) 28) sharpSub26_8_2 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 16, 24, 24] (3 : I) 28) ![32, 20, 28, 32] sharpLeaf26_374
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 20, 28, 32] : IV) (3 : I) 28 = ![32, 20, 28, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_8_2_ok
  · have eq : Function.update (![28, 16, 24, 24] : IV) (3 : I) 28 = ![28, 16, 24, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_374_ok

def sharpLeaf26_373 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_373_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 28, 24] ![32, 20, 32, 32] sharpLeaf26_373 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 16, 28, 24] ![32, 20, 32, 32] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_8_6 : GridTree := .split 2 28 sharpSub26_8_4 sharpLeaf26_373
theorem sharpSub26_8_6_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 24, 24] ![32, 20, 32, 32] sharpSub26_8_6 := by
  change (![28, 16, 24, 24] : IV) (2 : I) ≤ 28 ∧ 28 ≤ (![32, 20, 32, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 16, 24, 24] (Function.update ![32, 20, 32, 32] (2 : I) 28) sharpSub26_8_4 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 16, 24, 24] (2 : I) 28) ![32, 20, 32, 32] sharpLeaf26_373
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 20, 32, 32] : IV) (2 : I) 28 = ![32, 20, 28, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_8_4_ok
  · have eq : Function.update (![28, 16, 24, 24] : IV) (2 : I) 28 = ![28, 16, 28, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_373_ok

def sharpLeaf26_372 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_372_ok : tree19 sharpRay26 (1 : ℤ) ![28, 20, 24, 24] ![32, 24, 32, 32] sharpLeaf26_372 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 20, 24, 24] ![32, 24, 32, 32] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_8_8 : GridTree := .split 1 20 sharpSub26_8_6 sharpLeaf26_372
theorem sharpSub26_8_8_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 24, 24] ![32, 24, 32, 32] sharpSub26_8_8 := by
  change (![28, 16, 24, 24] : IV) (1 : I) ≤ 20 ∧ 20 ≤ (![32, 24, 32, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 16, 24, 24] (Function.update ![32, 24, 32, 32] (1 : I) 20) sharpSub26_8_6 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 16, 24, 24] (1 : I) 20) ![32, 24, 32, 32] sharpLeaf26_372
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 32, 32] : IV) (1 : I) 20 = ![32, 20, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_8_6_ok
  · have eq : Function.update (![28, 16, 24, 24] : IV) (1 : I) 20 = ![28, 20, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_372_ok

end MathProofs.ConcaveCoverage.Box
