import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_154 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_154_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 0, 0] ![32, 48, 16, 16] isoLeaf26_154 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 32, 0, 0] ![32, 48, 16, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_153 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_153_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 0, 16] ![24, 48, 16, 32] isoLeaf26_153 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 32, 0, 16] ![24, 48, 16, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_152 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_152_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 0, 16] ![32, 40, 8, 32] isoLeaf26_152 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 32, 0, 16] ![32, 40, 8, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_151 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_151_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 8, 16] ![32, 40, 16, 24] isoLeaf26_151 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 32, 8, 16] ![32, 40, 16, 24] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_150 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_150_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 8, 24] ![28, 40, 16, 32] isoLeaf26_150 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 32, 8, 24] ![28, 40, 16, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_149 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_149_ok : tree7 strictRay26 (1 : ℤ) ![28, 32, 8, 24] ![32, 40, 16, 32] isoLeaf26_149 := by
  change leaf7 strictRay26 (1 : ℤ) ![28, 32, 8, 24] ![32, 40, 16, 32] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_21_6 : GridTree := .split 0 28 isoLeaf26_150 isoLeaf26_149
theorem isoSub26_21_6_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 8, 24] ![32, 40, 16, 32] isoSub26_21_6 := by
  change (![24, 32, 8, 24] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 40, 16, 32] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 32, 8, 24] (Function.update ![32, 40, 16, 32] (0 : I) 28) isoLeaf26_150 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 32, 8, 24] (0 : I) 28) ![32, 40, 16, 32] isoLeaf26_149
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 40, 16, 32] : IV) (0 : I) 28 = ![28, 40, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_150_ok
  · have eq : Function.update (![24, 32, 8, 24] : IV) (0 : I) 28 = ![28, 32, 8, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_149_ok

def isoSub26_21_7 : GridTree := .split 3 24 isoLeaf26_151 isoSub26_21_6
theorem isoSub26_21_7_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 8, 16] ![32, 40, 16, 32] isoSub26_21_7 := by
  change (![24, 32, 8, 16] : IV) (3 : I) ≤ 24 ∧ 24 ≤ (![32, 40, 16, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 32, 8, 16] (Function.update ![32, 40, 16, 32] (3 : I) 24) isoLeaf26_151 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 32, 8, 16] (3 : I) 24) ![32, 40, 16, 32] isoSub26_21_6
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 40, 16, 32] : IV) (3 : I) 24 = ![32, 40, 16, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_151_ok
  · have eq : Function.update (![24, 32, 8, 16] : IV) (3 : I) 24 = ![24, 32, 8, 24] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_21_6_ok

def isoSub26_21_8 : GridTree := .split 2 8 isoLeaf26_152 isoSub26_21_7
theorem isoSub26_21_8_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 0, 16] ![32, 40, 16, 32] isoSub26_21_8 := by
  change (![24, 32, 0, 16] : IV) (2 : I) ≤ 8 ∧ 8 ≤ (![32, 40, 16, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 32, 0, 16] (Function.update ![32, 40, 16, 32] (2 : I) 8) isoLeaf26_152 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 32, 0, 16] (2 : I) 8) ![32, 40, 16, 32] isoSub26_21_7
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 40, 16, 32] : IV) (2 : I) 8 = ![32, 40, 8, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_152_ok
  · have eq : Function.update (![24, 32, 0, 16] : IV) (2 : I) 8 = ![24, 32, 8, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_21_7_ok

def isoLeaf26_148 : GridTree := .leaf (some (3 : M)) ![1, 1, 0, 1, 1, 1]
theorem isoLeaf26_148_ok : tree7 strictRay26 (1 : ℤ) ![24, 40, 0, 16] ![32, 48, 16, 32] isoLeaf26_148 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 40, 0, 16] ![32, 48, 16, 32] (some (3 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def isoSub26_21_10 : GridTree := .split 1 40 isoSub26_21_8 isoLeaf26_148
theorem isoSub26_21_10_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 0, 16] ![32, 48, 16, 32] isoSub26_21_10 := by
  change (![24, 32, 0, 16] : IV) (1 : I) ≤ 40 ∧ 40 ≤ (![32, 48, 16, 32] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 32, 0, 16] (Function.update ![32, 48, 16, 32] (1 : I) 40) isoSub26_21_8 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 32, 0, 16] (1 : I) 40) ![32, 48, 16, 32] isoLeaf26_148
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 16, 32] : IV) (1 : I) 40 = ![32, 40, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_21_8_ok
  · have eq : Function.update (![24, 32, 0, 16] : IV) (1 : I) 40 = ![24, 40, 0, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_148_ok

def isoSub26_21_11 : GridTree := .split 0 24 isoLeaf26_153 isoSub26_21_10
theorem isoSub26_21_11_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 0, 16] ![32, 48, 16, 32] isoSub26_21_11 := by
  change (![16, 32, 0, 16] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 48, 16, 32] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 32, 0, 16] (Function.update ![32, 48, 16, 32] (0 : I) 24) isoLeaf26_153 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 32, 0, 16] (0 : I) 24) ![32, 48, 16, 32] isoSub26_21_10
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 16, 32] : IV) (0 : I) 24 = ![24, 48, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_153_ok
  · have eq : Function.update (![16, 32, 0, 16] : IV) (0 : I) 24 = ![24, 32, 0, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_21_10_ok

def isoSub26_21_12 : GridTree := .split 3 16 isoLeaf26_154 isoSub26_21_11
theorem isoSub26_21_12_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 0, 0] ![32, 48, 16, 32] isoSub26_21_12 := by
  change (![16, 32, 0, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![32, 48, 16, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 32, 0, 0] (Function.update ![32, 48, 16, 32] (3 : I) 16) isoLeaf26_154 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 32, 0, 0] (3 : I) 16) ![32, 48, 16, 32] isoSub26_21_11
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 16, 32] : IV) (3 : I) 16 = ![32, 48, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_154_ok
  · have eq : Function.update (![16, 32, 0, 0] : IV) (3 : I) 16 = ![16, 32, 0, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_21_11_ok

end MathProofs.ConcaveCoverage.Box
