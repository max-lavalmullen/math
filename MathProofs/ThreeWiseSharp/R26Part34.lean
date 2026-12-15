import MathProofs.ThreeWiseSharp.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpLeaf26_202 : GridTree := .leaf (some (9 : M)) ![0, 2, 1, 1, 1, 1]
theorem sharpLeaf26_202_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 32, 32] ![20, 24, 40, 40] sharpLeaf26_202 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 16, 32, 32] ![20, 24, 40, 40] (some (9 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def sharpLeaf26_201 : GridTree := .leaf (some (12 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_201_ok : tree19 sharpRay26 (1 : ℤ) ![20, 16, 32, 32] ![24, 24, 40, 40] sharpLeaf26_201 := by
  change leaf19 sharpRay26 (1 : ℤ) ![20, 16, 32, 32] ![24, 24, 40, 40] (some (12 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_34_2 : GridTree := .split 0 20 sharpLeaf26_202 sharpLeaf26_201
theorem sharpSub26_34_2_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 32, 32] ![24, 24, 40, 40] sharpSub26_34_2 := by
  change (![16, 16, 32, 32] : IV) (0 : I) ≤ 20 ∧ 20 ≤ (![24, 24, 40, 40] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 16, 32, 32] (Function.update ![24, 24, 40, 40] (0 : I) 20) sharpLeaf26_202 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 16, 32, 32] (0 : I) 20) ![24, 24, 40, 40] sharpLeaf26_201
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 24, 40, 40] : IV) (0 : I) 20 = ![20, 24, 40, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_202_ok
  · have eq : Function.update (![16, 16, 32, 32] : IV) (0 : I) 20 = ![20, 16, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_201_ok

def sharpLeaf26_200 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_200_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 32, 40] ![24, 24, 40, 48] sharpLeaf26_200 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 16, 32, 40] ![24, 24, 40, 48] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_34_4 : GridTree := .split 3 40 sharpSub26_34_2 sharpLeaf26_200
theorem sharpSub26_34_4_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 32, 32] ![24, 24, 40, 48] sharpSub26_34_4 := by
  change (![16, 16, 32, 32] : IV) (3 : I) ≤ 40 ∧ 40 ≤ (![24, 24, 40, 48] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 16, 32, 32] (Function.update ![24, 24, 40, 48] (3 : I) 40) sharpSub26_34_2 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 16, 32, 32] (3 : I) 40) ![24, 24, 40, 48] sharpLeaf26_200
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 24, 40, 48] : IV) (3 : I) 40 = ![24, 24, 40, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_34_2_ok
  · have eq : Function.update (![16, 16, 32, 32] : IV) (3 : I) 40 = ![16, 16, 32, 40] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_200_ok

def sharpLeaf26_199 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_199_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 40, 32] ![24, 24, 48, 48] sharpLeaf26_199 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 16, 40, 32] ![24, 24, 48, 48] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_34_6 : GridTree := .split 2 40 sharpSub26_34_4 sharpLeaf26_199
theorem sharpSub26_34_6_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 32, 32] ![24, 24, 48, 48] sharpSub26_34_6 := by
  change (![16, 16, 32, 32] : IV) (2 : I) ≤ 40 ∧ 40 ≤ (![24, 24, 48, 48] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 16, 32, 32] (Function.update ![24, 24, 48, 48] (2 : I) 40) sharpSub26_34_4 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 16, 32, 32] (2 : I) 40) ![24, 24, 48, 48] sharpLeaf26_199
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 24, 48, 48] : IV) (2 : I) 40 = ![24, 24, 40, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_34_4_ok
  · have eq : Function.update (![16, 16, 32, 32] : IV) (2 : I) 40 = ![16, 16, 40, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_199_ok

def sharpLeaf26_198 : GridTree := .leaf (some (9 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_198_ok : tree19 sharpRay26 (1 : ℤ) ![16, 24, 32, 32] ![24, 32, 48, 48] sharpLeaf26_198 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 24, 32, 32] ![24, 32, 48, 48] (some (9 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_34_8 : GridTree := .split 1 24 sharpSub26_34_6 sharpLeaf26_198
theorem sharpSub26_34_8_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 32, 32] ![24, 32, 48, 48] sharpSub26_34_8 := by
  change (![16, 16, 32, 32] : IV) (1 : I) ≤ 24 ∧ 24 ≤ (![24, 32, 48, 48] : IV) (1 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 16, 32, 32] (Function.update ![24, 32, 48, 48] (1 : I) 24) sharpSub26_34_6 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 16, 32, 32] (1 : I) 24) ![24, 32, 48, 48] sharpLeaf26_198
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![24, 32, 48, 48] : IV) (1 : I) 24 = ![24, 24, 48, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_34_6_ok
  · have eq : Function.update (![16, 16, 32, 32] : IV) (1 : I) 24 = ![16, 24, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_198_ok

def sharpLeaf26_197 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_197_ok : tree19 sharpRay26 (1 : ℤ) ![24, 16, 32, 32] ![32, 32, 48, 48] sharpLeaf26_197 := by
  change leaf19 sharpRay26 (1 : ℤ) ![24, 16, 32, 32] ![32, 32, 48, 48] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_34_10 : GridTree := .split 0 24 sharpSub26_34_8 sharpLeaf26_197
theorem sharpSub26_34_10_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 32, 32] ![32, 32, 48, 48] sharpSub26_34_10 := by
  change (![16, 16, 32, 32] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 48, 48] : IV) (0 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 16, 32, 32] (Function.update ![32, 32, 48, 48] (0 : I) 24) sharpSub26_34_8 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 16, 32, 32] (0 : I) 24) ![32, 32, 48, 48] sharpLeaf26_197
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 48, 48] : IV) (0 : I) 24 = ![24, 32, 48, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_34_8_ok
  · have eq : Function.update (![16, 16, 32, 32] : IV) (0 : I) 24 = ![24, 16, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_197_ok

def sharpLeaf26_196 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_196_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 32, 48] ![32, 32, 48, 64] sharpLeaf26_196 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 16, 32, 48] ![32, 32, 48, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_34_12 : GridTree := .split 3 48 sharpSub26_34_10 sharpLeaf26_196
theorem sharpSub26_34_12_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 32, 32] ![32, 32, 48, 64] sharpSub26_34_12 := by
  change (![16, 16, 32, 32] : IV) (3 : I) ≤ 48 ∧ 48 ≤ (![32, 32, 48, 64] : IV) (3 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 16, 32, 32] (Function.update ![32, 32, 48, 64] (3 : I) 48) sharpSub26_34_10 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 16, 32, 32] (3 : I) 48) ![32, 32, 48, 64] sharpLeaf26_196
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 48, 64] : IV) (3 : I) 48 = ![32, 32, 48, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_34_10_ok
  · have eq : Function.update (![16, 16, 32, 32] : IV) (3 : I) 48 = ![16, 16, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_196_ok

def sharpLeaf26_195 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem sharpLeaf26_195_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 48, 32] ![32, 32, 64, 64] sharpLeaf26_195 := by
  change leaf19 sharpRay26 (1 : ℤ) ![16, 16, 48, 32] ![32, 32, 64, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def sharpSub26_34_14 : GridTree := .split 2 48 sharpSub26_34_12 sharpLeaf26_195
theorem sharpSub26_34_14_ok : tree19 sharpRay26 (1 : ℤ) ![16, 16, 32, 32] ![32, 32, 64, 64] sharpSub26_34_14 := by
  change (![16, 16, 32, 32] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![32, 32, 64, 64] : IV) (2 : I) ∧
    tree19 sharpRay26 (1 : ℤ) ![16, 16, 32, 32] (Function.update ![32, 32, 64, 64] (2 : I) 48) sharpSub26_34_12 ∧
    tree19 sharpRay26 (1 : ℤ) (Function.update ![16, 16, 32, 32] (2 : I) 48) ![32, 32, 64, 64] sharpLeaf26_195
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 64] : IV) (2 : I) 48 = ![32, 32, 48, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub26_34_12_ok
  · have eq : Function.update (![16, 16, 32, 32] : IV) (2 : I) 48 = ![16, 16, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpLeaf26_195_ok

end MathProofs.ConcaveCoverage.Box
