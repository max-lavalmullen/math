import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_173 : GridTree := .leaf (some (0 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_173_ok : tree7 strictRay26 (1 : ℤ) ![0, 0, 32, 32] ![16, 16, 64, 64] isoLeaf26_173 := by
  change leaf7 strictRay26 (1 : ℤ) ![0, 0, 32, 32] ![16, 16, 64, 64] (some (0 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_172 : GridTree := .leaf (some (0 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_172_ok : tree7 strictRay26 (1 : ℤ) ![0, 16, 32, 32] ![16, 32, 48, 48] isoLeaf26_172 := by
  change leaf7 strictRay26 (1 : ℤ) ![0, 16, 32, 32] ![16, 32, 48, 48] (some (0 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_171 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 1, 0, 1]
theorem isoLeaf26_171_ok : tree7 strictRay26 (1 : ℤ) ![0, 16, 32, 48] ![16, 32, 48, 64] isoLeaf26_171 := by
  change leaf7 strictRay26 (1 : ℤ) ![0, 16, 32, 48] ![16, 32, 48, 64] (some (0 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def isoSub26_18_3 : GridTree := .split 3 48 isoLeaf26_172 isoLeaf26_171
theorem isoSub26_18_3_ok : tree7 strictRay26 (1 : ℤ) ![0, 16, 32, 32] ![16, 32, 48, 64] isoSub26_18_3 := by
  change (![0, 16, 32, 32] : IV) (3 : I) ≤ 48 ∧ 48 ≤ (![16, 32, 48, 64] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![0, 16, 32, 32] (Function.update ![16, 32, 48, 64] (3 : I) 48) isoLeaf26_172 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![0, 16, 32, 32] (3 : I) 48) ![16, 32, 48, 64] isoLeaf26_171
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 32, 48, 64] : IV) (3 : I) 48 = ![16, 32, 48, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_172_ok
  · have eq : Function.update (![0, 16, 32, 32] : IV) (3 : I) 48 = ![0, 16, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_171_ok

def isoLeaf26_170 : GridTree := .leaf (some (9 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_170_ok : tree7 strictRay26 (1 : ℤ) ![0, 16, 48, 32] ![16, 32, 64, 64] isoLeaf26_170 := by
  change leaf7 strictRay26 (1 : ℤ) ![0, 16, 48, 32] ![16, 32, 64, 64] (some (9 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_18_5 : GridTree := .split 2 48 isoSub26_18_3 isoLeaf26_170
theorem isoSub26_18_5_ok : tree7 strictRay26 (1 : ℤ) ![0, 16, 32, 32] ![16, 32, 64, 64] isoSub26_18_5 := by
  change (![0, 16, 32, 32] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![16, 32, 64, 64] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![0, 16, 32, 32] (Function.update ![16, 32, 64, 64] (2 : I) 48) isoSub26_18_3 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![0, 16, 32, 32] (2 : I) 48) ![16, 32, 64, 64] isoLeaf26_170
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 32, 64, 64] : IV) (2 : I) 48 = ![16, 32, 48, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_18_3_ok
  · have eq : Function.update (![0, 16, 32, 32] : IV) (2 : I) 48 = ![0, 16, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_170_ok

def isoSub26_18_6 : GridTree := .split 1 16 isoLeaf26_173 isoSub26_18_5
theorem isoSub26_18_6_ok : tree7 strictRay26 (1 : ℤ) ![0, 0, 32, 32] ![16, 32, 64, 64] isoSub26_18_6 := by
  change (![0, 0, 32, 32] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![16, 32, 64, 64] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![0, 0, 32, 32] (Function.update ![16, 32, 64, 64] (1 : I) 16) isoLeaf26_173 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![0, 0, 32, 32] (1 : I) 16) ![16, 32, 64, 64] isoSub26_18_5
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 32, 64, 64] : IV) (1 : I) 16 = ![16, 16, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_173_ok
  · have eq : Function.update (![0, 0, 32, 32] : IV) (1 : I) 16 = ![0, 16, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_18_5_ok

end MathProofs.ConcaveCoverage.Box
