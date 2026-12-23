import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_86 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_86_ok : tree7 strictRay26 (1 : ℤ) ![32, 0, 0, 0] ![48, 16, 16, 16] isoLeaf26_86 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 0, 0, 0] ![48, 16, 16, 16] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_85 : GridTree := .leaf (some (3 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_85_ok : tree7 strictRay26 (1 : ℤ) ![32, 0, 0, 16] ![40, 16, 16, 32] isoLeaf26_85 := by
  change leaf7 strictRay26 (1 : ℤ) ![32, 0, 0, 16] ![40, 16, 16, 32] (some (3 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_84 : GridTree := .leaf (some (3 : M)) ![1, 1, 1, 1, 0, 1]
theorem isoLeaf26_84_ok : tree7 strictRay26 (1 : ℤ) ![40, 0, 0, 16] ![48, 16, 16, 32] isoLeaf26_84 := by
  change leaf7 strictRay26 (1 : ℤ) ![40, 0, 0, 16] ![48, 16, 16, 32] (some (3 : M)) ![1, 1, 1, 1, 0, 1]
  decide +kernel

def isoSub26_30_3 : GridTree := .split 0 40 isoLeaf26_85 isoLeaf26_84
theorem isoSub26_30_3_ok : tree7 strictRay26 (1 : ℤ) ![32, 0, 0, 16] ![48, 16, 16, 32] isoSub26_30_3 := by
  change (![32, 0, 0, 16] : IV) (0 : I) ≤ 40 ∧ 40 ≤ (![48, 16, 16, 32] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 0, 0, 16] (Function.update ![48, 16, 16, 32] (0 : I) 40) isoLeaf26_85 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 0, 0, 16] (0 : I) 40) ![48, 16, 16, 32] isoLeaf26_84
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 16, 16, 32] : IV) (0 : I) 40 = ![40, 16, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_85_ok
  · have eq : Function.update (![32, 0, 0, 16] : IV) (0 : I) 40 = ![40, 0, 0, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_84_ok

def isoSub26_30_4 : GridTree := .split 3 16 isoLeaf26_86 isoSub26_30_3
theorem isoSub26_30_4_ok : tree7 strictRay26 (1 : ℤ) ![32, 0, 0, 0] ![48, 16, 16, 32] isoSub26_30_4 := by
  change (![32, 0, 0, 0] : IV) (3 : I) ≤ 16 ∧ 16 ≤ (![48, 16, 16, 32] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![32, 0, 0, 0] (Function.update ![48, 16, 16, 32] (3 : I) 16) isoLeaf26_86 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![32, 0, 0, 0] (3 : I) 16) ![48, 16, 16, 32] isoSub26_30_3
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![48, 16, 16, 32] : IV) (3 : I) 16 = ![48, 16, 16, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_86_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (3 : I) 16 = ![32, 0, 0, 16] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_30_3_ok

end MathProofs.ConcaveCoverage.Box
