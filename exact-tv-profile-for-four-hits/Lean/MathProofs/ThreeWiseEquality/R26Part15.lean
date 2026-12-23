import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_194 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_194_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 32, 0] ![24, 32, 48, 16] isoLeaf26_194 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 16, 32, 0] ![24, 32, 48, 16] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_193 : GridTree := .leaf (some (15 : M)) ![1, 1, 1, 0, 1, 1]
theorem isoLeaf26_193_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 32, 0] ![32, 24, 48, 16] isoLeaf26_193 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 16, 32, 0] ![32, 24, 48, 16] (some (15 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def isoLeaf26_192 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_192_ok : tree7 strictRay26 (1 : ℤ) ![24, 24, 32, 0] ![32, 32, 40, 8] isoLeaf26_192 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 24, 32, 0] ![32, 32, 40, 8] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_191 : GridTree := .leaf (some (5 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_191_ok : tree7 strictRay26 (1 : ℤ) ![24, 24, 32, 8] ![28, 32, 40, 16] isoLeaf26_191 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 24, 32, 8] ![28, 32, 40, 16] (some (5 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_190 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_190_ok : tree7 strictRay26 (1 : ℤ) ![28, 24, 32, 8] ![32, 32, 40, 16] isoLeaf26_190 := by
  change leaf7 strictRay26 (1 : ℤ) ![28, 24, 32, 8] ![32, 32, 40, 16] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_15_5 : GridTree := .split 0 28 isoLeaf26_191 isoLeaf26_190
theorem isoSub26_15_5_ok : tree7 strictRay26 (1 : ℤ) ![24, 24, 32, 8] ![32, 32, 40, 16] isoSub26_15_5 := by
  change (![24, 24, 32, 8] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 32, 40, 16] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 24, 32, 8] (Function.update ![32, 32, 40, 16] (0 : I) 28) isoLeaf26_191 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 24, 32, 8] (0 : I) 28) ![32, 32, 40, 16] isoLeaf26_190
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 40, 16] : IV) (0 : I) 28 = ![28, 32, 40, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_191_ok
  · have eq : Function.update (![24, 24, 32, 8] : IV) (0 : I) 28 = ![28, 24, 32, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_190_ok

def isoSub26_15_6 : GridTree := .split 3 8 isoLeaf26_192 isoSub26_15_5
theorem isoSub26_15_6_ok : tree7 strictRay26 (1 : ℤ) ![24, 24, 32, 0] ![32, 32, 40, 16] isoSub26_15_6 := by
  change (![24, 24, 32, 0] : IV) (3 : I) ≤ 8 ∧ 8 ≤ (![32, 32, 40, 16] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 24, 32, 0] (Function.update ![32, 32, 40, 16] (3 : I) 8) isoLeaf26_192 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 24, 32, 0] (3 : I) 8) ![32, 32, 40, 16] isoSub26_15_5
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 40, 16] : IV) (3 : I) 8 = ![32, 32, 40, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_192_ok
  · have eq : Function.update (![24, 24, 32, 0] : IV) (3 : I) 8 = ![24, 24, 32, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_15_5_ok

def isoLeaf26_189 : GridTree := .leaf (some (3 : M)) ![1, 1, 1, 0, 1, 1]
theorem isoLeaf26_189_ok : tree7 strictRay26 (1 : ℤ) ![24, 24, 40, 0] ![32, 32, 48, 16] isoLeaf26_189 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 24, 40, 0] ![32, 32, 48, 16] (some (3 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def isoSub26_15_8 : GridTree := .split 2 40 isoSub26_15_6 isoLeaf26_189
theorem isoSub26_15_8_ok : tree7 strictRay26 (1 : ℤ) ![24, 24, 32, 0] ![32, 32, 48, 16] isoSub26_15_8 := by
  change (![24, 24, 32, 0] : IV) (2 : I) ≤ 40 ∧ 40 ≤ (![32, 32, 48, 16] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 24, 32, 0] (Function.update ![32, 32, 48, 16] (2 : I) 40) isoSub26_15_6 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 24, 32, 0] (2 : I) 40) ![32, 32, 48, 16] isoLeaf26_189
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 48, 16] : IV) (2 : I) 40 = ![32, 32, 40, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_15_6_ok
  · have eq : Function.update (![24, 24, 32, 0] : IV) (2 : I) 40 = ![24, 24, 40, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_189_ok

def isoSub26_15_9 : GridTree := .split 1 24 isoLeaf26_193 isoSub26_15_8
theorem isoSub26_15_9_ok : tree7 strictRay26 (1 : ℤ) ![24, 16, 32, 0] ![32, 32, 48, 16] isoSub26_15_9 := by
  change (![24, 16, 32, 0] : IV) (1 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 48, 16] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 16, 32, 0] (Function.update ![32, 32, 48, 16] (1 : I) 24) isoLeaf26_193 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 16, 32, 0] (1 : I) 24) ![32, 32, 48, 16] isoSub26_15_8
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 48, 16] : IV) (1 : I) 24 = ![32, 24, 48, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_193_ok
  · have eq : Function.update (![24, 16, 32, 0] : IV) (1 : I) 24 = ![24, 24, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_15_8_ok

def isoSub26_15_10 : GridTree := .split 0 24 isoLeaf26_194 isoSub26_15_9
theorem isoSub26_15_10_ok : tree7 strictRay26 (1 : ℤ) ![16, 16, 32, 0] ![32, 32, 48, 16] isoSub26_15_10 := by
  change (![16, 16, 32, 0] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 32, 48, 16] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 16, 32, 0] (Function.update ![32, 32, 48, 16] (0 : I) 24) isoLeaf26_194 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 16, 32, 0] (0 : I) 24) ![32, 32, 48, 16] isoSub26_15_9
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 48, 16] : IV) (0 : I) 24 = ![24, 32, 48, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_194_ok
  · have eq : Function.update (![16, 16, 32, 0] : IV) (0 : I) 24 = ![24, 16, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_15_9_ok

end MathProofs.ConcaveCoverage.Box
