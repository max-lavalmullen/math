import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_127 : GridTree := .leaf (some (0 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_127_ok : tree7 strictRay26 (1 : ℤ) ![0, 32, 0, 32] ![16, 48, 16, 64] isoLeaf26_127 := by
  change leaf7 strictRay26 (1 : ℤ) ![0, 32, 0, 32] ![16, 48, 16, 64] (some (0 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_126 : GridTree := .leaf (some (0 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_126_ok : tree7 strictRay26 (1 : ℤ) ![0, 32, 16, 32] ![16, 48, 32, 48] isoLeaf26_126 := by
  change leaf7 strictRay26 (1 : ℤ) ![0, 32, 16, 32] ![16, 48, 32, 48] (some (0 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_125 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 1, 0, 1]
theorem isoLeaf26_125_ok : tree7 strictRay26 (1 : ℤ) ![0, 32, 16, 48] ![16, 48, 32, 64] isoLeaf26_125 := by
  change leaf7 strictRay26 (1 : ℤ) ![0, 32, 16, 48] ![16, 48, 32, 64] (some (0 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def isoSub26_25_3 : GridTree := .split 3 48 isoLeaf26_126 isoLeaf26_125
theorem isoSub26_25_3_ok : tree7 strictRay26 (1 : ℤ) ![0, 32, 16, 32] ![16, 48, 32, 64] isoSub26_25_3 := by
  change (![0, 32, 16, 32] : IV) (3 : I) ≤ 48 ∧ 48 ≤ (![16, 48, 32, 64] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![0, 32, 16, 32] (Function.update ![16, 48, 32, 64] (3 : I) 48) isoLeaf26_126 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![0, 32, 16, 32] (3 : I) 48) ![16, 48, 32, 64] isoLeaf26_125
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 48, 32, 64] : IV) (3 : I) 48 = ![16, 48, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_126_ok
  · have eq : Function.update (![0, 32, 16, 32] : IV) (3 : I) 48 = ![0, 32, 16, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_125_ok

def isoSub26_25_4 : GridTree := .split 2 16 isoLeaf26_127 isoSub26_25_3
theorem isoSub26_25_4_ok : tree7 strictRay26 (1 : ℤ) ![0, 32, 0, 32] ![16, 48, 32, 64] isoSub26_25_4 := by
  change (![0, 32, 0, 32] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![16, 48, 32, 64] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![0, 32, 0, 32] (Function.update ![16, 48, 32, 64] (2 : I) 16) isoLeaf26_127 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![0, 32, 0, 32] (2 : I) 16) ![16, 48, 32, 64] isoSub26_25_3
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 48, 32, 64] : IV) (2 : I) 16 = ![16, 48, 16, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_127_ok
  · have eq : Function.update (![0, 32, 0, 32] : IV) (2 : I) 16 = ![0, 32, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_25_3_ok

def isoLeaf26_124 : GridTree := .leaf (some (0 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_124_ok : tree7 strictRay26 (1 : ℤ) ![0, 48, 0, 32] ![16, 64, 16, 64] isoLeaf26_124 := by
  change leaf7 strictRay26 (1 : ℤ) ![0, 48, 0, 32] ![16, 64, 16, 64] (some (0 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_123 : GridTree := .leaf (some (9 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_123_ok : tree7 strictRay26 (1 : ℤ) ![0, 48, 16, 32] ![16, 64, 32, 64] isoLeaf26_123 := by
  change leaf7 strictRay26 (1 : ℤ) ![0, 48, 16, 32] ![16, 64, 32, 64] (some (9 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_25_7 : GridTree := .split 2 16 isoLeaf26_124 isoLeaf26_123
theorem isoSub26_25_7_ok : tree7 strictRay26 (1 : ℤ) ![0, 48, 0, 32] ![16, 64, 32, 64] isoSub26_25_7 := by
  change (![0, 48, 0, 32] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![16, 64, 32, 64] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![0, 48, 0, 32] (Function.update ![16, 64, 32, 64] (2 : I) 16) isoLeaf26_124 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![0, 48, 0, 32] (2 : I) 16) ![16, 64, 32, 64] isoLeaf26_123
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 64, 32, 64] : IV) (2 : I) 16 = ![16, 64, 16, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_124_ok
  · have eq : Function.update (![0, 48, 0, 32] : IV) (2 : I) 16 = ![0, 48, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_123_ok

def isoSub26_25_8 : GridTree := .split 1 48 isoSub26_25_4 isoSub26_25_7
theorem isoSub26_25_8_ok : tree7 strictRay26 (1 : ℤ) ![0, 32, 0, 32] ![16, 64, 32, 64] isoSub26_25_8 := by
  change (![0, 32, 0, 32] : IV) (1 : I) ≤ 48 ∧ 48 ≤ (![16, 64, 32, 64] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![0, 32, 0, 32] (Function.update ![16, 64, 32, 64] (1 : I) 48) isoSub26_25_4 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![0, 32, 0, 32] (1 : I) 48) ![16, 64, 32, 64] isoSub26_25_7
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 64, 32, 64] : IV) (1 : I) 48 = ![16, 48, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_25_4_ok
  · have eq : Function.update (![0, 32, 0, 32] : IV) (1 : I) 48 = ![0, 48, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_25_7_ok

end MathProofs.ConcaveCoverage.Box
