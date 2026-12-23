import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_109 : GridTree := .leaf (some (0 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_109_ok : tree7 strictRay26 (1 : ℤ) ![0, 32, 32, 0] ![16, 48, 48, 32] isoLeaf26_109 := by
  change leaf7 strictRay26 (1 : ℤ) ![0, 32, 32, 0] ![16, 48, 48, 32] (some (0 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_108 : GridTree := .leaf (some (0 : M)) ![1, 1, 1, 0, 1, 1]
theorem isoLeaf26_108_ok : tree7 strictRay26 (1 : ℤ) ![0, 32, 48, 0] ![16, 48, 64, 32] isoLeaf26_108 := by
  change leaf7 strictRay26 (1 : ℤ) ![0, 32, 48, 0] ![16, 48, 64, 32] (some (0 : M)) ![1, 1, 1, 0, 1, 1]
  decide +kernel

def isoSub26_27_2 : GridTree := .split 2 48 isoLeaf26_109 isoLeaf26_108
theorem isoSub26_27_2_ok : tree7 strictRay26 (1 : ℤ) ![0, 32, 32, 0] ![16, 48, 64, 32] isoSub26_27_2 := by
  change (![0, 32, 32, 0] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![16, 48, 64, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![0, 32, 32, 0] (Function.update ![16, 48, 64, 32] (2 : I) 48) isoLeaf26_109 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![0, 32, 32, 0] (2 : I) 48) ![16, 48, 64, 32] isoLeaf26_108
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 48, 64, 32] : IV) (2 : I) 48 = ![16, 48, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_109_ok
  · have eq : Function.update (![0, 32, 32, 0] : IV) (2 : I) 48 = ![0, 32, 48, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_108_ok

def isoLeaf26_107 : GridTree := .leaf (some (0 : M)) ![1, 1, 0, 1, 1, 1]
theorem isoLeaf26_107_ok : tree7 strictRay26 (1 : ℤ) ![0, 48, 32, 0] ![16, 64, 48, 32] isoLeaf26_107 := by
  change leaf7 strictRay26 (1 : ℤ) ![0, 48, 32, 0] ![16, 64, 48, 32] (some (0 : M)) ![1, 1, 0, 1, 1, 1]
  decide +kernel

def isoLeaf26_106 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_106_ok : tree7 strictRay26 (1 : ℤ) ![0, 48, 48, 0] ![16, 64, 64, 32] isoLeaf26_106 := by
  change leaf7 strictRay26 (1 : ℤ) ![0, 48, 48, 0] ![16, 64, 64, 32] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_27_5 : GridTree := .split 2 48 isoLeaf26_107 isoLeaf26_106
theorem isoSub26_27_5_ok : tree7 strictRay26 (1 : ℤ) ![0, 48, 32, 0] ![16, 64, 64, 32] isoSub26_27_5 := by
  change (![0, 48, 32, 0] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![16, 64, 64, 32] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![0, 48, 32, 0] (Function.update ![16, 64, 64, 32] (2 : I) 48) isoLeaf26_107 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![0, 48, 32, 0] (2 : I) 48) ![16, 64, 64, 32] isoLeaf26_106
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 64, 64, 32] : IV) (2 : I) 48 = ![16, 64, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_107_ok
  · have eq : Function.update (![0, 48, 32, 0] : IV) (2 : I) 48 = ![0, 48, 48, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_106_ok

def isoSub26_27_6 : GridTree := .split 1 48 isoSub26_27_2 isoSub26_27_5
theorem isoSub26_27_6_ok : tree7 strictRay26 (1 : ℤ) ![0, 32, 32, 0] ![16, 64, 64, 32] isoSub26_27_6 := by
  change (![0, 32, 32, 0] : IV) (1 : I) ≤ 48 ∧ 48 ≤ (![16, 64, 64, 32] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![0, 32, 32, 0] (Function.update ![16, 64, 64, 32] (1 : I) 48) isoSub26_27_2 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![0, 32, 32, 0] (1 : I) 48) ![16, 64, 64, 32] isoSub26_27_5
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 64, 64, 32] : IV) (1 : I) 48 = ![16, 48, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_27_2_ok
  · have eq : Function.update (![0, 32, 32, 0] : IV) (1 : I) 48 = ![0, 48, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_27_5_ok

end MathProofs.ConcaveCoverage.Box
