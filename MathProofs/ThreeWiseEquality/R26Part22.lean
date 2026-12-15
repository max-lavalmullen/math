import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_147 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_147_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 16, 0] ![24, 48, 32, 16] isoLeaf26_147 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 32, 16, 0] ![24, 48, 32, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_146 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_146_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 16, 0] ![32, 40, 24, 16] isoLeaf26_146 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 32, 16, 0] ![32, 40, 24, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_145 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_145_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 24, 0] ![32, 40, 32, 8] isoLeaf26_145 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 32, 24, 0] ![32, 40, 32, 8] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_144 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_144_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 24, 8] ![28, 40, 32, 16] isoLeaf26_144 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 32, 24, 8] ![28, 40, 32, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_143 : GridTree := .leaf (some (3 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_143_ok : tree7 strictRay26 (1 : ℤ) ![28, 32, 24, 8] ![32, 40, 32, 16] isoLeaf26_143 := by
  change leaf7 strictRay26 (1 : ℤ) ![28, 32, 24, 8] ![32, 40, 32, 16] (some (3 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_22_5 : GridTree := .split 0 28 isoLeaf26_144 isoLeaf26_143
theorem isoSub26_22_5_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 24, 8] ![32, 40, 32, 16] isoSub26_22_5 := by
  change (![24, 32, 24, 8] : IV) (0 : I) ≤ 28 ∧ 28 ≤ (![32, 40, 32, 16] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 32, 24, 8] (Function.update ![32, 40, 32, 16] (0 : I) 28) isoLeaf26_144 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 32, 24, 8] (0 : I) 28) ![32, 40, 32, 16] isoLeaf26_143
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 40, 32, 16] : IV) (0 : I) 28 = ![28, 40, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_144_ok
  · have eq : Function.update (![24, 32, 24, 8] : IV) (0 : I) 28 = ![28, 32, 24, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_143_ok

def isoSub26_22_6 : GridTree := .split 3 8 isoLeaf26_145 isoSub26_22_5
theorem isoSub26_22_6_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 24, 0] ![32, 40, 32, 16] isoSub26_22_6 := by
  change (![24, 32, 24, 0] : IV) (3 : I) ≤ 8 ∧ 8 ≤ (![32, 40, 32, 16] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 32, 24, 0] (Function.update ![32, 40, 32, 16] (3 : I) 8) isoLeaf26_145 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 32, 24, 0] (3 : I) 8) ![32, 40, 32, 16] isoSub26_22_5
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 40, 32, 16] : IV) (3 : I) 8 = ![32, 40, 32, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_145_ok
  · have eq : Function.update (![24, 32, 24, 0] : IV) (3 : I) 8 = ![24, 32, 24, 8] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_22_5_ok

def isoSub26_22_7 : GridTree := .split 2 24 isoLeaf26_146 isoSub26_22_6
theorem isoSub26_22_7_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 16, 0] ![32, 40, 32, 16] isoSub26_22_7 := by
  change (![24, 32, 16, 0] : IV) (2 : I) ≤ 24 ∧ 24 ≤ (![32, 40, 32, 16] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 32, 16, 0] (Function.update ![32, 40, 32, 16] (2 : I) 24) isoLeaf26_146 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 32, 16, 0] (2 : I) 24) ![32, 40, 32, 16] isoSub26_22_6
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 40, 32, 16] : IV) (2 : I) 24 = ![32, 40, 24, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_146_ok
  · have eq : Function.update (![24, 32, 16, 0] : IV) (2 : I) 24 = ![24, 32, 24, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_22_6_ok

def isoLeaf26_142 : GridTree := .leaf (some (3 : M)) ![1, 1, 0, 1, 1, 1]
theorem isoLeaf26_142_ok : tree7 strictRay26 (1 : ℤ) ![24, 40, 16, 0] ![32, 48, 32, 16] isoLeaf26_142 := by
  change leaf7 strictRay26 (1 : ℤ) ![24, 40, 16, 0] ![32, 48, 32, 16] (some (3 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def isoSub26_22_9 : GridTree := .split 1 40 isoSub26_22_7 isoLeaf26_142
theorem isoSub26_22_9_ok : tree7 strictRay26 (1 : ℤ) ![24, 32, 16, 0] ![32, 48, 32, 16] isoSub26_22_9 := by
  change (![24, 32, 16, 0] : IV) (1 : I) ≤ 40 ∧ 40 ≤ (![32, 48, 32, 16] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![24, 32, 16, 0] (Function.update ![32, 48, 32, 16] (1 : I) 40) isoSub26_22_7 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![24, 32, 16, 0] (1 : I) 40) ![32, 48, 32, 16] isoLeaf26_142
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 32, 16] : IV) (1 : I) 40 = ![32, 40, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_22_7_ok
  · have eq : Function.update (![24, 32, 16, 0] : IV) (1 : I) 40 = ![24, 40, 16, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_142_ok

def isoSub26_22_10 : GridTree := .split 0 24 isoLeaf26_147 isoSub26_22_9
theorem isoSub26_22_10_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 16, 0] ![32, 48, 32, 16] isoSub26_22_10 := by
  change (![16, 32, 16, 0] : IV) (0 : I) ≤ 24 ∧ 24 ≤ (![32, 48, 32, 16] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![16, 32, 16, 0] (Function.update ![32, 48, 32, 16] (0 : I) 24) isoLeaf26_147 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![16, 32, 16, 0] (0 : I) 24) ![32, 48, 32, 16] isoSub26_22_9
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 48, 32, 16] : IV) (0 : I) 24 = ![24, 48, 32, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_147_ok
  · have eq : Function.update (![16, 32, 16, 0] : IV) (0 : I) 24 = ![24, 32, 16, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_22_9_ok

end MathProofs.ConcaveCoverage.Box
