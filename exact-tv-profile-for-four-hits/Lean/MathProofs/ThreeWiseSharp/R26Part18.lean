import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_302 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_302_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 16, 32] ![24, 24, 24, 48] sharpLeaf26_302 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 16, 16, 32] ![24, 24, 24, 48] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_301 : GridTree := .leaf (some (12 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_301_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 24, 32] ![24, 24, 32, 40] sharpLeaf26_301 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 16, 24, 32] ![24, 24, 32, 40] (some (12 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_300 : GridTree := .leaf (some (12 : M)) ![1, 1, 1, 1, 0, 1]
theorem sharpLeaf26_300_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 24, 40] ![24, 24, 32, 48] sharpLeaf26_300 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 16, 24, 40] ![24, 24, 32, 48] (some (12 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def sharpSub26_18_3 : GridTree := .split 3 40 sharpLeaf26_301 sharpLeaf26_300
theorem sharpSub26_18_3_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 24, 32] ![24, 24, 32, 48] sharpSub26_18_3 := by
  change (![16, 16, 24, 32] : IV) (3 : I) ≤ 40 ∧ 40 ≤ (![24, 24, 32, 48] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 16, 24, 32] (Function.update ![24, 24, 32, 48] (3 : I) 40) sharpLeaf26_301 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 16, 24, 32] (3 : I) 40) ![24, 24, 32, 48] sharpLeaf26_300
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 24, 32, 48] : IV) (3 : I) 40 = ![24, 24, 32, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_301_ok
  · have eq : Function.update (![16, 16, 24, 32] : IV) (3 : I) 40 = ![16, 16, 24, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_300_ok

def sharpSub26_18_4 : GridTree := .split 2 24 sharpLeaf26_302 sharpSub26_18_3
theorem sharpSub26_18_4_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 16, 32] ![24, 24, 32, 48] sharpSub26_18_4 := by
  change (![16, 16, 16, 32] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![24, 24, 32, 48] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 16, 16, 32] (Function.update ![24, 24, 32, 48] (2 : I) 24) sharpLeaf26_302 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 16, 16, 32] (2 : I) 24) ![24, 24, 32, 48] sharpSub26_18_3
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 24, 32, 48] : IV) (2 : I) 24 = ![24, 24, 24, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_302_ok
  · have eq : Function.update (![16, 16, 16, 32] : IV) (2 : I) 24 = ![16, 16, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_18_3_ok

def sharpLeaf26_299 : GridTree := .leaf (some (10 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_299_ok : tree19 sharpRay26 (1 : ℤ) ![16, 24, 16, 32] ![24, 32, 24, 40] sharpLeaf26_299 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 24, 16, 32] ![24, 32, 24, 40] (some (10 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_298 : GridTree := .leaf (some (10 : M)) ![1, 1, 1, 1, 0, 1]
theorem sharpLeaf26_298_ok : tree19 sharpRay26 (1 : ℤ) ![16, 24, 16, 40] ![24, 32, 24, 48] sharpLeaf26_298 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 24, 16, 40] ![24, 32, 24, 48] (some (10 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def sharpSub26_18_7 : GridTree := .split 3 40 sharpLeaf26_299 sharpLeaf26_298
theorem sharpSub26_18_7_ok : tree19 sharpRay26 (1 : ℤ) ![16, 24, 16, 32] ![24, 32, 24, 48] sharpSub26_18_7 := by
  change (![16, 24, 16, 32] : IV) (3 : I) ≤ 40 ∧ 40 ≤ (![24, 32, 24, 48] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 24, 16, 32] (Function.update ![24, 32, 24, 48] (3 : I) 40) sharpLeaf26_299 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 24, 16, 32] (3 : I) 40) ![24, 32, 24, 48] sharpLeaf26_298
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 24, 48] : IV) (3 : I) 40 = ![24, 32, 24, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_299_ok
  · have eq : Function.update (![16, 24, 16, 32] : IV) (3 : I) 40 = ![16, 24, 16, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_298_ok

def sharpLeaf26_297 : GridTree := .leaf (some (9 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_297_ok : tree19 sharpRay26 (1 : ℤ) ![16, 24, 24, 32] ![20, 32, 32, 40] sharpLeaf26_297 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 24, 24, 32] ![20, 32, 32, 40] (some (9 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_296 : GridTree := .leaf (some (15 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_296_ok : tree19 sharpRay26 (1 : ℤ) ![20, 24, 24, 32] ![24, 32, 32, 40] sharpLeaf26_296 := by
  change leaf19 sharpRay26 (1 : ℤ) ![20, 24, 24, 32] ![24, 32, 32, 40] (some (15 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_18_10 : GridTree := .split 0 20 sharpLeaf26_297 sharpLeaf26_296
theorem sharpSub26_18_10_ok : tree19 sharpRay26 (1 : ℤ) ![16, 24, 24, 32] ![24, 32, 32, 40] sharpSub26_18_10 := by
  change (![16, 24, 24, 32] : IV) (0 : I) ≤ 20 ∧ 20 ≤ (![24, 32, 32, 40] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 24, 24, 32] (Function.update ![24, 32, 32, 40] (0 : I) 20) sharpLeaf26_297 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 24, 24, 32] (0 : I) 20) ![24, 32, 32, 40] sharpLeaf26_296
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 32, 40] : IV) (0 : I) 20 = ![20, 32, 32, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_297_ok
  · have eq : Function.update (![16, 24, 24, 32] : IV) (0 : I) 20 = ![20, 24, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_296_ok

def sharpLeaf26_295 : GridTree := .leaf (some (6 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_295_ok : tree19 sharpRay26 (1 : ℤ) ![16, 24, 24, 40] ![24, 32, 32, 48] sharpLeaf26_295 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 24, 24, 40] ![24, 32, 32, 48] (some (6 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_18_12 : GridTree := .split 3 40 sharpSub26_18_10 sharpLeaf26_295
theorem sharpSub26_18_12_ok : tree19 sharpRay26 (1 : ℤ) ![16, 24, 24, 32] ![24, 32, 32, 48] sharpSub26_18_12 := by
  change (![16, 24, 24, 32] : IV) (3 : I) ≤ 40 ∧ 40 ≤ (![24, 32, 32, 48] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 24, 24, 32] (Function.update ![24, 32, 32, 48] (3 : I) 40) sharpSub26_18_10 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 24, 24, 32] (3 : I) 40) ![24, 32, 32, 48] sharpLeaf26_295
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 32, 48] : IV) (3 : I) 40 = ![24, 32, 32, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_18_10_ok
  · have eq : Function.update (![16, 24, 24, 32] : IV) (3 : I) 40 = ![16, 24, 24, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_295_ok

def sharpSub26_18_13 : GridTree := .split 2 24 sharpSub26_18_7 sharpSub26_18_12
theorem sharpSub26_18_13_ok : tree19 sharpRay26 (1 : ℤ) ![16, 24, 16, 32] ![24, 32, 32, 48] sharpSub26_18_13 := by
  change (![16, 24, 16, 32] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![24, 32, 32, 48] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 24, 16, 32] (Function.update ![24, 32, 32, 48] (2 : I) 24) sharpSub26_18_7 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 24, 16, 32] (2 : I) 24) ![24, 32, 32, 48] sharpSub26_18_12
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 32, 48] : IV) (2 : I) 24 = ![24, 32, 24, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_18_7_ok
  · have eq : Function.update (![16, 24, 16, 32] : IV) (2 : I) 24 = ![16, 24, 24, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_18_12_ok

def sharpSub26_18_14 : GridTree := .split 1 24 sharpSub26_18_4 sharpSub26_18_13
theorem sharpSub26_18_14_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 16, 32] ![24, 32, 32, 48] sharpSub26_18_14 := by
  change (![16, 16, 16, 32] : IV) (1 : I) ≤ 24 ∧ 24 ≤ (![24, 32, 32, 48] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 16, 16, 32] (Function.update ![24, 32, 32, 48] (1 : I) 24) sharpSub26_18_4 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 16, 16, 32] (1 : I) 24) ![24, 32, 32, 48] sharpSub26_18_13
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 32, 48] : IV) (1 : I) 24 = ![24, 24, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_18_4_ok
  · have eq : Function.update (![16, 16, 16, 32] : IV) (1 : I) 24 = ![16, 24, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_18_13_ok

end MathProofs.ConcaveCoverage.Box
