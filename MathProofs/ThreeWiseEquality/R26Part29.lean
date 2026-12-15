import MathProofs.ThreeWiseEquality.Ray26

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf26_92 : GridTree := .leaf (some (0 : M)) ![0, 2, 1, 1, 1, 1]
theorem isoLeaf26_92_ok : tree7 strictRay26 (1 : ℤ) ![0, 32, 32, 32] ![8, 48, 48, 48] isoLeaf26_92 := by
  change leaf7 strictRay26 (1 : ℤ) ![0, 32, 32, 32] ![8, 48, 48, 48] (some (0 : M)) ![0, 2, 1, 1, 1, 1]
  decide +kernel

def isoLeaf26_91 : GridTree := .leaf (some (9 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_91_ok : tree7 strictRay26 (1 : ℤ) ![8, 32, 32, 32] ![16, 48, 48, 48] isoLeaf26_91 := by
  change leaf7 strictRay26 (1 : ℤ) ![8, 32, 32, 32] ![16, 48, 48, 48] (some (9 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_29_2 : GridTree := .split 0 8 isoLeaf26_92 isoLeaf26_91
theorem isoSub26_29_2_ok : tree7 strictRay26 (1 : ℤ) ![0, 32, 32, 32] ![16, 48, 48, 48] isoSub26_29_2 := by
  change (![0, 32, 32, 32] : IV) (0 : I) ≤ 8 ∧ 8 ≤ (![16, 48, 48, 48] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![0, 32, 32, 32] (Function.update ![16, 48, 48, 48] (0 : I) 8) isoLeaf26_92 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![0, 32, 32, 32] (0 : I) 8) ![16, 48, 48, 48] isoLeaf26_91
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 48, 48, 48] : IV) (0 : I) 8 = ![8, 48, 48, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_92_ok
  · have eq : Function.update (![0, 32, 32, 32] : IV) (0 : I) 8 = ![8, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_91_ok

def isoLeaf26_90 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_90_ok : tree7 strictRay26 (1 : ℤ) ![0, 32, 32, 48] ![16, 48, 48, 64] isoLeaf26_90 := by
  change leaf7 strictRay26 (1 : ℤ) ![0, 32, 32, 48] ![16, 48, 48, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_29_4 : GridTree := .split 3 48 isoSub26_29_2 isoLeaf26_90
theorem isoSub26_29_4_ok : tree7 strictRay26 (1 : ℤ) ![0, 32, 32, 32] ![16, 48, 48, 64] isoSub26_29_4 := by
  change (![0, 32, 32, 32] : IV) (3 : I) ≤ 48 ∧ 48 ≤ (![16, 48, 48, 64] : IV) (3 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![0, 32, 32, 32] (Function.update ![16, 48, 48, 64] (3 : I) 48) isoSub26_29_2 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![0, 32, 32, 32] (3 : I) 48) ![16, 48, 48, 64] isoLeaf26_90
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 48, 48, 64] : IV) (3 : I) 48 = ![16, 48, 48, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_29_2_ok
  · have eq : Function.update (![0, 32, 32, 32] : IV) (3 : I) 48 = ![0, 32, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_90_ok

def isoLeaf26_89 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_89_ok : tree7 strictRay26 (1 : ℤ) ![0, 32, 48, 32] ![16, 48, 64, 64] isoLeaf26_89 := by
  change leaf7 strictRay26 (1 : ℤ) ![0, 32, 48, 32] ![16, 48, 64, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_29_6 : GridTree := .split 2 48 isoSub26_29_4 isoLeaf26_89
theorem isoSub26_29_6_ok : tree7 strictRay26 (1 : ℤ) ![0, 32, 32, 32] ![16, 48, 64, 64] isoSub26_29_6 := by
  change (![0, 32, 32, 32] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![16, 48, 64, 64] : IV) (2 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![0, 32, 32, 32] (Function.update ![16, 48, 64, 64] (2 : I) 48) isoSub26_29_4 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![0, 32, 32, 32] (2 : I) 48) ![16, 48, 64, 64] isoLeaf26_89
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 48, 64, 64] : IV) (2 : I) 48 = ![16, 48, 48, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_29_4_ok
  · have eq : Function.update (![0, 32, 32, 32] : IV) (2 : I) 48 = ![0, 32, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_89_ok

def isoLeaf26_88 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_88_ok : tree7 strictRay26 (1 : ℤ) ![0, 48, 32, 32] ![16, 64, 64, 64] isoLeaf26_88 := by
  change leaf7 strictRay26 (1 : ℤ) ![0, 48, 32, 32] ![16, 64, 64, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_29_8 : GridTree := .split 1 48 isoSub26_29_6 isoLeaf26_88
theorem isoSub26_29_8_ok : tree7 strictRay26 (1 : ℤ) ![0, 32, 32, 32] ![16, 64, 64, 64] isoSub26_29_8 := by
  change (![0, 32, 32, 32] : IV) (1 : I) ≤ 48 ∧ 48 ≤ (![16, 64, 64, 64] : IV) (1 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![0, 32, 32, 32] (Function.update ![16, 64, 64, 64] (1 : I) 48) isoSub26_29_6 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![0, 32, 32, 32] (1 : I) 48) ![16, 64, 64, 64] isoLeaf26_88
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 64, 64, 64] : IV) (1 : I) 48 = ![16, 48, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_29_6_ok
  · have eq : Function.update (![0, 32, 32, 32] : IV) (1 : I) 48 = ![0, 48, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_88_ok

def isoLeaf26_87 : GridTree := .leaf (some (0 : M)) ![2, 0, 0, 0, 0, 1]
theorem isoLeaf26_87_ok : tree7 strictRay26 (1 : ℤ) ![16, 32, 32, 32] ![32, 64, 64, 64] isoLeaf26_87 := by
  change leaf7 strictRay26 (1 : ℤ) ![16, 32, 32, 32] ![32, 64, 64, 64] (some (0 : M)) ![2, 0, 0, 0, 0, 1]
  decide +kernel

def isoSub26_29_10 : GridTree := .split 0 16 isoSub26_29_8 isoLeaf26_87
theorem isoSub26_29_10_ok : tree7 strictRay26 (1 : ℤ) ![0, 32, 32, 32] ![32, 64, 64, 64] isoSub26_29_10 := by
  change (![0, 32, 32, 32] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 64, 64, 64] : IV) (0 : I) ∧
    tree7 strictRay26 (1 : ℤ) ![0, 32, 32, 32] (Function.update ![32, 64, 64, 64] (0 : I) 16) isoSub26_29_8 ∧
    tree7 strictRay26 (1 : ℤ) (Function.update ![0, 32, 32, 32] (0 : I) 16) ![32, 64, 64, 64] isoLeaf26_87
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 64] : IV) (0 : I) 16 = ![16, 64, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub26_29_8_ok
  · have eq : Function.update (![0, 32, 32, 32] : IV) (0 : I) 16 = ![16, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf26_87_ok

end MathProofs.ConcaveCoverage.Box
