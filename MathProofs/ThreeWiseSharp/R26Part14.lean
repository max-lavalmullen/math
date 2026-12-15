import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_330 : GridTree := .leaf (some (15 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_330_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 24, 24] ![26, 28, 28, 28] sharpLeaf26_330 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 24, 24, 24] ![26, 28, 28, 28] (some (15 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_329 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_329_ok : tree19 sharpRay26 (1 : ℤ) ![26, 24, 24, 24] ![28, 28, 28, 28] sharpLeaf26_329 := by
  change leaf19 sharpRay26 (1 : ℤ) ![26, 24, 24, 24] ![28, 28, 28, 28] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_14_2 : GridTree := .split 0 26 sharpLeaf26_330 sharpLeaf26_329
theorem sharpSub26_14_2_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 24, 24] ![28, 28, 28, 28] sharpSub26_14_2 := by
  change (![24, 24, 24, 24] : IV) (0 : I) ≤ 26 ∧ 26 ≤ (![28, 28, 28, 28] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 24, 24] (Function.update ![28, 28, 28, 28] (0 : I) 26) sharpLeaf26_330 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 24, 24] (0 : I) 26) ![28, 28, 28, 28] sharpLeaf26_329
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 28, 28, 28] : IV) (0 : I) 26 = ![26, 28, 28, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_330_ok
  · have eq : Function.update (![24, 24, 24, 24] : IV) (0 : I) 26 = ![26, 24, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_329_ok

def sharpLeaf26_328 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_328_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 24, 28] ![28, 28, 28, 32] sharpLeaf26_328 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 24, 24, 28] ![28, 28, 28, 32] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_14_4 : GridTree := .split 3 28 sharpSub26_14_2 sharpLeaf26_328
theorem sharpSub26_14_4_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 24, 24] ![28, 28, 28, 32] sharpSub26_14_4 := by
  change (![24, 24, 24, 24] : IV) (3 : I) ≤ 28 ∧ 28 ≤ (![28, 28, 28, 32] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 24, 24] (Function.update ![28, 28, 28, 32] (3 : I) 28) sharpSub26_14_2 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 24, 24] (3 : I) 28) ![28, 28, 28, 32] sharpLeaf26_328
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 28, 28, 32] : IV) (3 : I) 28 = ![28, 28, 28, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_14_2_ok
  · have eq : Function.update (![24, 24, 24, 24] : IV) (3 : I) 28 = ![24, 24, 24, 28] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_328_ok

def sharpLeaf26_327 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_327_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 28, 24] ![28, 28, 32, 32] sharpLeaf26_327 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 24, 28, 24] ![28, 28, 32, 32] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_14_6 : GridTree := .split 2 28 sharpSub26_14_4 sharpLeaf26_327
theorem sharpSub26_14_6_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 24, 24] ![28, 28, 32, 32] sharpSub26_14_6 := by
  change (![24, 24, 24, 24] : IV) (2 : I) ≤ 28 ∧ 28 ≤ (![28, 28, 32, 32] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 24, 24] (Function.update ![28, 28, 32, 32] (2 : I) 28) sharpSub26_14_4 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 24, 24] (2 : I) 28) ![28, 28, 32, 32] sharpLeaf26_327
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 28, 32, 32] : IV) (2 : I) 28 = ![28, 28, 28, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_14_4_ok
  · have eq : Function.update (![24, 24, 24, 24] : IV) (2 : I) 28 = ![24, 24, 28, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_327_ok

def sharpLeaf26_326 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_326_ok : tree19 sharpRay26 (1 : ℤ) ![24, 28, 24, 24] ![28, 32, 32, 32] sharpLeaf26_326 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 28, 24, 24] ![28, 32, 32, 32] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_14_8 : GridTree := .split 1 28 sharpSub26_14_6 sharpLeaf26_326
theorem sharpSub26_14_8_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 24, 24] ![28, 32, 32, 32] sharpSub26_14_8 := by
  change (![24, 24, 24, 24] : IV) (1 : I) ≤ 28 ∧ 28 ≤ (![28, 32, 32, 32] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 24, 24] (Function.update ![28, 32, 32, 32] (1 : I) 28) sharpSub26_14_6 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 24, 24] (1 : I) 28) ![28, 32, 32, 32] sharpLeaf26_326
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 32, 32, 32] : IV) (1 : I) 28 = ![28, 28, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_14_6_ok
  · have eq : Function.update (![24, 24, 24, 24] : IV) (1 : I) 28 = ![24, 28, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_326_ok

def sharpLeaf26_325 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_325_ok : tree19 sharpRay26 (1 : ℤ) ![28, 24, 24, 24] ![32, 32, 32, 32] sharpLeaf26_325 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 24, 24, 24] ![32, 32, 32, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_14_10 : GridTree := .split 0 28 sharpSub26_14_8 sharpLeaf26_325
theorem sharpSub26_14_10_ok : tree19 sharpRay26 (1 : ℤ) ![24, 24, 24, 24] ![32, 32, 32, 32] sharpSub26_14_10 := by
  change (![24, 24, 24, 24] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 32, 32, 32] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 24, 24, 24] (Function.update ![32, 32, 32, 32] (0 : I) 28) sharpSub26_14_8 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 24, 24, 24] (0 : I) 28) ![32, 32, 32, 32] sharpLeaf26_325
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 32] : IV) (0 : I) 28 = ![28, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_14_8_ok
  · have eq : Function.update (![24, 24, 24, 24] : IV) (0 : I) 28 = ![28, 24, 24, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_325_ok

end MathProofs.ConcaveCoverage.Box
