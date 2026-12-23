import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_335 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_335_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 24, 16] ![30, 28, 28, 20] sharpLeaf26_335 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 24, 24, 16] ![30, 28, 28, 20] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_334 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_334_ok : tree19 sharpRay26 (1 : ℤ) ![30, 24, 24, 16] ![32, 28, 28, 20] sharpLeaf26_334 := by
  change leaf19 sharpRay26 (1 : ℤ) ![30, 24, 24, 16] ![32, 28, 28, 20] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_13_2 : GridTree := .split 0 30 sharpLeaf26_335 sharpLeaf26_334
theorem sharpSub26_13_2_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 24, 16] ![32, 28, 28, 20] sharpSub26_13_2 := by
  change (![28, 24, 24, 16] : IV) (0 : I) ≤ 30 ∧ 30 ≤ (![32, 28, 28, 20] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 24, 24, 16] (Function.update ![32, 28, 28, 20] (0 : I) 30) sharpLeaf26_335 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 24, 24, 16] (0 : I) 30) ![32, 28, 28, 20] sharpLeaf26_334
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 28, 28, 20] : IV) (0 : I) 30 = ![30, 28, 28, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_335_ok
  · have eq : Function.update (![28, 24, 24, 16] : IV) (0 : I) 30 = ![30, 24, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_334_ok

def sharpLeaf26_333 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_333_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 24, 20] ![32, 28, 28, 24] sharpLeaf26_333 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 24, 24, 20] ![32, 28, 28, 24] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_13_4 : GridTree := .split 3 20 sharpSub26_13_2 sharpLeaf26_333
theorem sharpSub26_13_4_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 24, 16] ![32, 28, 28, 24] sharpSub26_13_4 := by
  change (![28, 24, 24, 16] : IV) (3 : I) ≤ 20 ∧ 20 ≤ (![32, 28, 28, 24] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 24, 24, 16] (Function.update ![32, 28, 28, 24] (3 : I) 20) sharpSub26_13_2 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 24, 24, 16] (3 : I) 20) ![32, 28, 28, 24] sharpLeaf26_333
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 28, 28, 24] : IV) (3 : I) 20 = ![32, 28, 28, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_13_2_ok
  · have eq : Function.update (![28, 24, 24, 16] : IV) (3 : I) 20 = ![28, 24, 24, 20] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_333_ok

def sharpLeaf26_332 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_332_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 28, 16] ![32, 28, 32, 24] sharpLeaf26_332 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 24, 28, 16] ![32, 28, 32, 24] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_13_6 : GridTree := .split 2 28 sharpSub26_13_4 sharpLeaf26_332
theorem sharpSub26_13_6_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 24, 16] ![32, 28, 32, 24] sharpSub26_13_6 := by
  change (![28, 24, 24, 16] : IV) (2 : I) ≤ 28 ∧ 28 ≤ (![32, 28, 32, 24] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 24, 24, 16] (Function.update ![32, 28, 32, 24] (2 : I) 28) sharpSub26_13_4 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 24, 24, 16] (2 : I) 28) ![32, 28, 32, 24] sharpLeaf26_332
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 28, 32, 24] : IV) (2 : I) 28 = ![32, 28, 28, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_13_4_ok
  · have eq : Function.update (![28, 24, 24, 16] : IV) (2 : I) 28 = ![28, 24, 28, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_332_ok

def sharpLeaf26_331 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_331_ok : tree19 sharpRay26 (1 : ℤ) ![28, 28, 24, 16] ![32, 32, 32, 24] sharpLeaf26_331 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 28, 24, 16] ![32, 32, 32, 24] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_13_8 : GridTree := .split 1 28 sharpSub26_13_6 sharpLeaf26_331
theorem sharpSub26_13_8_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 24, 16] ![32, 32, 32, 24] sharpSub26_13_8 := by
  change (![28, 24, 24, 16] : IV) (1 : I) ≤ 28 ∧ 28 ≤ (![32, 32, 32, 24] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 24, 24, 16] (Function.update ![32, 32, 32, 24] (1 : I) 28) sharpSub26_13_6 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 24, 24, 16] (1 : I) 28) ![32, 32, 32, 24] sharpLeaf26_331
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 24] : IV) (1 : I) 28 = ![32, 28, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_13_6_ok
  · have eq : Function.update (![28, 24, 24, 16] : IV) (1 : I) 28 = ![28, 28, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_331_ok

end MathProofs.ConcaveCoverage.Box
