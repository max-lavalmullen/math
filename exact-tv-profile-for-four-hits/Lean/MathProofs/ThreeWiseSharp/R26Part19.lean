import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_294 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_294_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 16, 32] ![28, 20, 24, 40] sharpLeaf26_294 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 16, 16, 32] ![28, 20, 24, 40] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_293 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_293_ok : tree19 sharpRay26 (1 : ℤ) ![24, 20, 16, 32] ![28, 24, 20, 40] sharpLeaf26_293 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 20, 16, 32] ![28, 24, 20, 40] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_292 : GridTree := .leaf (some (6 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_292_ok : tree19 sharpRay26 (1 : ℤ) ![24, 20, 20, 32] ![26, 24, 24, 36] sharpLeaf26_292 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 20, 20, 32] ![26, 24, 24, 36] (some (6 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_291 : GridTree := .leaf (some (6 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_291_ok : tree19 sharpRay26 (1 : ℤ) ![26, 20, 20, 32] ![28, 24, 24, 36] sharpLeaf26_291 := by
  change leaf19 sharpRay26 (1 : ℤ) ![26, 20, 20, 32] ![28, 24, 24, 36] (some (6 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_19_4 : GridTree := .split 0 26 sharpLeaf26_292 sharpLeaf26_291
theorem sharpSub26_19_4_ok : tree19 sharpRay26 (1 : ℤ) ![24, 20, 20, 32] ![28, 24, 24, 36] sharpSub26_19_4 := by
  change (![24, 20, 20, 32] : IV) (0 : I) ≤ 26 ∧ 26 ≤ (![28, 24, 24, 36] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 20, 20, 32] (Function.update ![28, 24, 24, 36] (0 : I) 26) sharpLeaf26_292 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 20, 20, 32] (0 : I) 26) ![28, 24, 24, 36] sharpLeaf26_291
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 24, 24, 36] : IV) (0 : I) 26 = ![26, 24, 24, 36] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_292_ok
  · have eq : Function.update (![24, 20, 20, 32] : IV) (0 : I) 26 = ![26, 20, 20, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_291_ok

def sharpLeaf26_290 : GridTree := .leaf (some (6 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_290_ok : tree19 sharpRay26 (1 : ℤ) ![24, 20, 20, 36] ![28, 24, 24, 40] sharpLeaf26_290 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 20, 20, 36] ![28, 24, 24, 40] (some (6 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_19_6 : GridTree := .split 3 36 sharpSub26_19_4 sharpLeaf26_290
theorem sharpSub26_19_6_ok : tree19 sharpRay26 (1 : ℤ) ![24, 20, 20, 32] ![28, 24, 24, 40] sharpSub26_19_6 := by
  change (![24, 20, 20, 32] : IV) (3 : I) ≤ 36 ∧ 36 ≤ (![28, 24, 24, 40] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 20, 20, 32] (Function.update ![28, 24, 24, 40] (3 : I) 36) sharpSub26_19_4 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 20, 20, 32] (3 : I) 36) ![28, 24, 24, 40] sharpLeaf26_290
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 24, 24, 40] : IV) (3 : I) 36 = ![28, 24, 24, 36] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_19_4_ok
  · have eq : Function.update (![24, 20, 20, 32] : IV) (3 : I) 36 = ![24, 20, 20, 36] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_290_ok

def sharpSub26_19_7 : GridTree := .split 2 20 sharpLeaf26_293 sharpSub26_19_6
theorem sharpSub26_19_7_ok : tree19 sharpRay26 (1 : ℤ) ![24, 20, 16, 32] ![28, 24, 24, 40] sharpSub26_19_7 := by
  change (![24, 20, 16, 32] : IV) (2 : I) ≤ 20 ∧ 20 ≤ (![28, 24, 24, 40] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 20, 16, 32] (Function.update ![28, 24, 24, 40] (2 : I) 20) sharpLeaf26_293 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 20, 16, 32] (2 : I) 20) ![28, 24, 24, 40] sharpSub26_19_6
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 24, 24, 40] : IV) (2 : I) 20 = ![28, 24, 20, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_293_ok
  · have eq : Function.update (![24, 20, 16, 32] : IV) (2 : I) 20 = ![24, 20, 20, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_19_6_ok

def sharpSub26_19_8 : GridTree := .split 1 20 sharpLeaf26_294 sharpSub26_19_7
theorem sharpSub26_19_8_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 16, 32] ![28, 24, 24, 40] sharpSub26_19_8 := by
  change (![24, 16, 16, 32] : IV) (1 : I) ≤ 20 ∧ 20 ≤ (![28, 24, 24, 40] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 16, 32] (Function.update ![28, 24, 24, 40] (1 : I) 20) sharpLeaf26_294 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 16, 32] (1 : I) 20) ![28, 24, 24, 40] sharpSub26_19_7
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![28, 24, 24, 40] : IV) (1 : I) 20 = ![28, 20, 24, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_294_ok
  · have eq : Function.update (![24, 16, 16, 32] : IV) (1 : I) 20 = ![24, 20, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_19_7_ok

def sharpLeaf26_289 : GridTree := .leaf (some (6 : M)) ![1, 1, 1, 1, 0, 1]
theorem sharpLeaf26_289_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 16, 32] ![32, 20, 20, 40] sharpLeaf26_289 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 16, 16, 32] ![32, 20, 20, 40] (some (6 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def sharpLeaf26_288 : GridTree := .leaf (some (6 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_288_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 20, 32] ![32, 20, 24, 40] sharpLeaf26_288 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 16, 20, 32] ![32, 20, 24, 40] (some (6 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_19_11 : GridTree := .split 2 20 sharpLeaf26_289 sharpLeaf26_288
theorem sharpSub26_19_11_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 16, 32] ![32, 20, 24, 40] sharpSub26_19_11 := by
  change (![28, 16, 16, 32] : IV) (2 : I) ≤ 20 ∧ 20 ≤ (![32, 20, 24, 40] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 16, 16, 32] (Function.update ![32, 20, 24, 40] (2 : I) 20) sharpLeaf26_289 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 16, 16, 32] (2 : I) 20) ![32, 20, 24, 40] sharpLeaf26_288
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 20, 24, 40] : IV) (2 : I) 20 = ![32, 20, 20, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_289_ok
  · have eq : Function.update (![28, 16, 16, 32] : IV) (2 : I) 20 = ![28, 16, 20, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_288_ok

def sharpLeaf26_287 : GridTree := .leaf (some (6 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_287_ok : tree19 sharpRay26 (1 : ℤ) ![28, 20, 16, 32] ![32, 24, 24, 40] sharpLeaf26_287 := by
  change leaf19 sharpRay26 (1 : ℤ) ![28, 20, 16, 32] ![32, 24, 24, 40] (some (6 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_19_13 : GridTree := .split 1 20 sharpSub26_19_11 sharpLeaf26_287
theorem sharpSub26_19_13_ok : tree19 sharpRay26 (1 : ℤ) ![28, 16, 16, 32] ![32, 24, 24, 40] sharpSub26_19_13 := by
  change (![28, 16, 16, 32] : IV) (1 : I) ≤ 20 ∧ 20 ≤ (![32, 24, 24, 40] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![28, 16, 16, 32] (Function.update ![32, 24, 24, 40] (1 : I) 20) sharpSub26_19_11 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![28, 16, 16, 32] (1 : I) 20) ![32, 24, 24, 40] sharpLeaf26_287
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 24, 40] : IV) (1 : I) 20 = ![32, 20, 24, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_19_11_ok
  · have eq : Function.update (![28, 16, 16, 32] : IV) (1 : I) 20 = ![28, 20, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_287_ok

def sharpSub26_19_14 : GridTree := .split 0 28 sharpSub26_19_8 sharpSub26_19_13
theorem sharpSub26_19_14_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 16, 32] ![32, 24, 24, 40] sharpSub26_19_14 := by
  change (![24, 16, 16, 32] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 24, 24, 40] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 16, 32] (Function.update ![32, 24, 24, 40] (0 : I) 28) sharpSub26_19_8 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 16, 32] (0 : I) 28) ![32, 24, 24, 40] sharpSub26_19_13
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 24, 40] : IV) (0 : I) 28 = ![28, 24, 24, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_19_8_ok
  · have eq : Function.update (![24, 16, 16, 32] : IV) (0 : I) 28 = ![28, 16, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_19_13_ok

def sharpLeaf26_286 : GridTree := .leaf (some (6 : M)) ![1, 1, 1, 1, 0, 1]
theorem sharpLeaf26_286_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 16, 40] ![32, 24, 24, 48] sharpLeaf26_286 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 16, 16, 40] ![32, 24, 24, 48] (some (6 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def sharpSub26_19_16 : GridTree := .split 3 40 sharpSub26_19_14 sharpLeaf26_286
theorem sharpSub26_19_16_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 16, 32] ![32, 24, 24, 48] sharpSub26_19_16 := by
  change (![24, 16, 16, 32] : IV) (3 : I) ≤ 40 ∧ 40 ≤ (![32, 24, 24, 48] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![24, 16, 16, 32] (Function.update ![32, 24, 24, 48] (3 : I) 40) sharpSub26_19_14 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![24, 16, 16, 32] (3 : I) 40) ![32, 24, 24, 48] sharpLeaf26_286
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 24, 24, 48] : IV) (3 : I) 40 = ![32, 24, 24, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_19_14_ok
  · have eq : Function.update (![24, 16, 16, 32] : IV) (3 : I) 40 = ![24, 16, 16, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_286_ok

end MathProofs.ConcaveCoverage.Box
