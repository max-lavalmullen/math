import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_202 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_202_ok : tree7 strictRay26 (1 : ℤ) ![16, 0, 32, 0] ![32, 16, 48, 16] isoLeaf26_202 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 0, 32, 0] ![32, 16, 48, 16] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_201 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_201_ok : tree7 strictRay26 (1 : ℤ) ![16, 0, 32, 16] ![24, 16, 48, 32] isoLeaf26_201 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 0, 32, 16] ![24, 16, 48, 32] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_200 : GridTree := .leaf (some (5 : M)) ![1, 1, 1, 0, 1, 1]
theorem isoLeaf26_200_ok : tree7 strictRay26 (1 : ℤ) ![24, 0, 32, 16] ![32, 8, 48, 32] isoLeaf26_200 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 0, 32, 16] ![32, 8, 48, 32] (some (5 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def isoLeaf26_199 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_199_ok : tree7 strictRay26 (1 : ℤ) ![24, 8, 32, 16] ![32, 16, 40, 24] isoLeaf26_199 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 8, 32, 16] ![32, 16, 40, 24] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_198 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_198_ok : tree7 strictRay26 (1 : ℤ) ![24, 8, 32, 24] ![28, 16, 40, 32] isoLeaf26_198 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 8, 32, 24] ![28, 16, 40, 32] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_197 : GridTree := .leaf (some (5 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_197_ok : tree7 strictRay26 (1 : ℤ) ![28, 8, 32, 24] ![32, 16, 40, 32] isoLeaf26_197 := by
  change leaf7 strictRay26 (1 : ℤ) ![28, 8, 32, 24] ![32, 16, 40, 32] (some (5 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_14_6 : GridTree := .split 0 28 isoLeaf26_198 isoLeaf26_197
theorem isoSub26_14_6_ok : tree7 strictRay26 (1 : ℤ) ![24, 8, 32, 24] ![32, 16, 40, 32] isoSub26_14_6 := by
  change (![24, 8, 32, 24] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 16, 40, 32] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 8, 32, 24] (Function.update ![32, 16, 40, 32] (0 : I) 28) isoLeaf26_198 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 8, 32, 24] (0 : I) 28) ![32, 16, 40, 32] isoLeaf26_197
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 40, 32] : IV) (0 : I) 28 = ![28, 16, 40, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_198_ok
  · have eq : Function.update (![24, 8, 32, 24] : IV) (0 : I) 28 = ![28, 8, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_197_ok

def isoSub26_14_7 : GridTree := .split 3 24 isoLeaf26_199 isoSub26_14_6
theorem isoSub26_14_7_ok : tree7 strictRay26 (1 : ℤ) ![24, 8, 32, 16] ![32, 16, 40, 32] isoSub26_14_7 := by
  change (![24, 8, 32, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![32, 16, 40, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 8, 32, 16] (Function.update ![32, 16, 40, 32] (3 : I) 24) isoLeaf26_199 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 8, 32, 16] (3 : I) 24) ![32, 16, 40, 32] isoSub26_14_6
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 40, 32] : IV) (3 : I) 24 = ![32, 16, 40, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_199_ok
  · have eq : Function.update (![24, 8, 32, 16] : IV) (3 : I) 24 = ![24, 8, 32, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_14_6_ok

def isoLeaf26_196 : GridTree := .leaf (some (5 : M)) ![1, 1, 1, 0, 1, 1]
theorem isoLeaf26_196_ok : tree7 strictRay26 (1 : ℤ) ![24, 8, 40, 16] ![32, 16, 48, 32] isoLeaf26_196 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 8, 40, 16] ![32, 16, 48, 32] (some (5 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def isoSub26_14_9 : GridTree := .split 2 40 isoSub26_14_7 isoLeaf26_196
theorem isoSub26_14_9_ok : tree7 strictRay26 (1 : ℤ) ![24, 8, 32, 16] ![32, 16, 48, 32] isoSub26_14_9 := by
  change (![24, 8, 32, 16] : IV) (2 : I) ≤ 40 ∧ 40 ≤ (![32, 16, 48, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 8, 32, 16] (Function.update ![32, 16, 48, 32] (2 : I) 40) isoSub26_14_7 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 8, 32, 16] (2 : I) 40) ![32, 16, 48, 32] isoLeaf26_196
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 48, 32] : IV) (2 : I) 40 = ![32, 16, 40, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_14_7_ok
  · have eq : Function.update (![24, 8, 32, 16] : IV) (2 : I) 40 = ![24, 8, 40, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_196_ok

def isoSub26_14_10 : GridTree := .split 1 8 isoLeaf26_200 isoSub26_14_9
theorem isoSub26_14_10_ok : tree7 strictRay26 (1 : ℤ) ![24, 0, 32, 16] ![32, 16, 48, 32] isoSub26_14_10 := by
  change (![24, 0, 32, 16] : IV) (1 : I) ≤ 8 ∧ 8 ≤ (![32, 16, 48, 32] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 0, 32, 16] (Function.update ![32, 16, 48, 32] (1 : I) 8) isoLeaf26_200 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 0, 32, 16] (1 : I) 8) ![32, 16, 48, 32] isoSub26_14_9
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 48, 32] : IV) (1 : I) 8 = ![32, 8, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_200_ok
  · have eq : Function.update (![24, 0, 32, 16] : IV) (1 : I) 8 = ![24, 8, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_14_9_ok

def isoSub26_14_11 : GridTree := .split 0 24 isoLeaf26_201 isoSub26_14_10
theorem isoSub26_14_11_ok : tree7 strictRay26 (1 : ℤ) ![16, 0, 32, 16] ![32, 16, 48, 32] isoSub26_14_11 := by
  change (![16, 0, 32, 16] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 16, 48, 32] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 0, 32, 16] (Function.update ![32, 16, 48, 32] (0 : I) 24) isoLeaf26_201 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 0, 32, 16] (0 : I) 24) ![32, 16, 48, 32] isoSub26_14_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 48, 32] : IV) (0 : I) 24 = ![24, 16, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_201_ok
  · have eq : Function.update (![16, 0, 32, 16] : IV) (0 : I) 24 = ![24, 0, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_14_10_ok

def isoSub26_14_12 : GridTree := .split 3 16 isoLeaf26_202 isoSub26_14_11
theorem isoSub26_14_12_ok : tree7 strictRay26 (1 : ℤ) ![16, 0, 32, 0] ![32, 16, 48, 32] isoSub26_14_12 := by
  change (![16, 0, 32, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![32, 16, 48, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 0, 32, 0] (Function.update ![32, 16, 48, 32] (3 : I) 16) isoLeaf26_202 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 0, 32, 0] (3 : I) 16) ![32, 16, 48, 32] isoSub26_14_11
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 48, 32] : IV) (3 : I) 16 = ![32, 16, 48, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_202_ok
  · have eq : Function.update (![16, 0, 32, 0] : IV) (3 : I) 16 = ![16, 0, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_14_11_ok

def isoLeaf26_195 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 0, 1, 1]
theorem isoLeaf26_195_ok : tree7 strictRay26 (1 : ℤ) ![16, 0, 48, 0] ![32, 16, 64, 32] isoLeaf26_195 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 0, 48, 0] ![32, 16, 64, 32] (some (0 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def isoSub26_14_14 : GridTree := .split 2 48 isoSub26_14_12 isoLeaf26_195
theorem isoSub26_14_14_ok : tree7 strictRay26 (1 : ℤ) ![16, 0, 32, 0] ![32, 16, 64, 32] isoSub26_14_14 := by
  change (![16, 0, 32, 0] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![32, 16, 64, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 0, 32, 0] (Function.update ![32, 16, 64, 32] (2 : I) 48) isoSub26_14_12 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 0, 32, 0] (2 : I) 48) ![32, 16, 64, 32] isoLeaf26_195
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 16, 64, 32] : IV) (2 : I) 48 = ![32, 16, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_14_12_ok
  · have eq : Function.update (![16, 0, 32, 0] : IV) (2 : I) 48 = ![16, 0, 48, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_195_ok

end MathProofs.ConcaveCoverage.Box
