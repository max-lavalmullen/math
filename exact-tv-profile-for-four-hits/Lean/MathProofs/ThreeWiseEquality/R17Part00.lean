import MathProofs.ThreeWiseEquality.Ray17

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoLeaf17_45 : GridTree := .leaf (some (5 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf17_45_ok : tree7 strictRay17 (1 : ℤ) ![0, 0, 0, 0] ![32, 32, 32, 32] isoLeaf17_45 := by
  change leaf7 strictRay17 (1 : ℤ) ![0, 0, 0, 0] ![32, 32, 32, 32] (some (5 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf17_44 : GridTree := .leaf (some (5 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf17_44_ok : tree7 strictRay17 (1 : ℤ) ![0, 0, 0, 32] ![16, 16, 16, 64] isoLeaf17_44 := by
  change leaf7 strictRay17 (1 : ℤ) ![0, 0, 0, 32] ![16, 16, 16, 64] (some (5 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf17_43 : GridTree := .leaf (some (6 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf17_43_ok : tree7 strictRay17 (1 : ℤ) ![0, 0, 16, 32] ![16, 16, 32, 48] isoLeaf17_43 := by
  change leaf7 strictRay17 (1 : ℤ) ![0, 0, 16, 32] ![16, 16, 32, 48] (some (6 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf17_42 : GridTree := .leaf (some (5 : M)) ![1, 1, 1, 0, 0, 1]
theorem isoLeaf17_42_ok : tree7 strictRay17 (1 : ℤ) ![0, 0, 16, 48] ![16, 16, 32, 64] isoLeaf17_42 := by
  change leaf7 strictRay17 (1 : ℤ) ![0, 0, 16, 48] ![16, 16, 32, 64] (some (5 : M)) ![1, 1, 1, 0, 0, 1]
  decide +kernel

def isoSub17_0_4 : GridTree := .split 3 48 isoLeaf17_43 isoLeaf17_42
theorem isoSub17_0_4_ok : tree7 strictRay17 (1 : ℤ) ![0, 0, 16, 32] ![16, 16, 32, 64] isoSub17_0_4 := by
  change (![0, 0, 16, 32] : IV) (3 : I) ≤ 48 ∧ 48 ≤ (![16, 16, 32, 64] : IV) (3 : I) ∧
    tree7 strictRay17 (1 : ℤ) ![0, 0, 16, 32] (Function.update ![16, 16, 32, 64] (3 : I) 48) isoLeaf17_43 ∧
    tree7 strictRay17 (1 : ℤ) (Function.update ![0, 0, 16, 32] (3 : I) 48) ![16, 16, 32, 64] isoLeaf17_42
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 16, 32, 64] : IV) (3 : I) 48 = ![16, 16, 32, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf17_43_ok
  · have eq : Function.update (![0, 0, 16, 32] : IV) (3 : I) 48 = ![0, 0, 16, 48] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf17_42_ok

def isoSub17_0_5 : GridTree := .split 2 16 isoLeaf17_44 isoSub17_0_4
theorem isoSub17_0_5_ok : tree7 strictRay17 (1 : ℤ) ![0, 0, 0, 32] ![16, 16, 32, 64] isoSub17_0_5 := by
  change (![0, 0, 0, 32] : IV) (2 : I) ≤ 16 ∧ 16 ≤ (![16, 16, 32, 64] : IV) (2 : I) ∧
    tree7 strictRay17 (1 : ℤ) ![0, 0, 0, 32] (Function.update ![16, 16, 32, 64] (2 : I) 16) isoLeaf17_44 ∧
    tree7 strictRay17 (1 : ℤ) (Function.update ![0, 0, 0, 32] (2 : I) 16) ![16, 16, 32, 64] isoSub17_0_4
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 16, 32, 64] : IV) (2 : I) 16 = ![16, 16, 16, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf17_44_ok
  · have eq : Function.update (![0, 0, 0, 32] : IV) (2 : I) 16 = ![0, 0, 16, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub17_0_4_ok

def isoLeaf17_41 : GridTree := .leaf (some (6 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf17_41_ok : tree7 strictRay17 (1 : ℤ) ![0, 16, 0, 32] ![16, 32, 32, 64] isoLeaf17_41 := by
  change leaf7 strictRay17 (1 : ℤ) ![0, 16, 0, 32] ![16, 32, 32, 64] (some (6 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoSub17_0_7 : GridTree := .split 1 16 isoSub17_0_5 isoLeaf17_41
theorem isoSub17_0_7_ok : tree7 strictRay17 (1 : ℤ) ![0, 0, 0, 32] ![16, 32, 32, 64] isoSub17_0_7 := by
  change (![0, 0, 0, 32] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![16, 32, 32, 64] : IV) (1 : I) ∧
    tree7 strictRay17 (1 : ℤ) ![0, 0, 0, 32] (Function.update ![16, 32, 32, 64] (1 : I) 16) isoSub17_0_5 ∧
    tree7 strictRay17 (1 : ℤ) (Function.update ![0, 0, 0, 32] (1 : I) 16) ![16, 32, 32, 64] isoLeaf17_41
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 32, 32, 64] : IV) (1 : I) 16 = ![16, 16, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub17_0_5_ok
  · have eq : Function.update (![0, 0, 0, 32] : IV) (1 : I) 16 = ![0, 16, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf17_41_ok

def isoLeaf17_40 : GridTree := .leaf (some (6 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf17_40_ok : tree7 strictRay17 (1 : ℤ) ![16, 0, 0, 32] ![32, 32, 32, 64] isoLeaf17_40 := by
  change leaf7 strictRay17 (1 : ℤ) ![16, 0, 0, 32] ![32, 32, 32, 64] (some (6 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoSub17_0_9 : GridTree := .split 0 16 isoSub17_0_7 isoLeaf17_40
theorem isoSub17_0_9_ok : tree7 strictRay17 (1 : ℤ) ![0, 0, 0, 32] ![32, 32, 32, 64] isoSub17_0_9 := by
  change (![0, 0, 0, 32] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 32, 64] : IV) (0 : I) ∧
    tree7 strictRay17 (1 : ℤ) ![0, 0, 0, 32] (Function.update ![32, 32, 32, 64] (0 : I) 16) isoSub17_0_7 ∧
    tree7 strictRay17 (1 : ℤ) (Function.update ![0, 0, 0, 32] (0 : I) 16) ![32, 32, 32, 64] isoLeaf17_40
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 64] : IV) (0 : I) 16 = ![16, 32, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub17_0_7_ok
  · have eq : Function.update (![0, 0, 0, 32] : IV) (0 : I) 16 = ![16, 0, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf17_40_ok

def isoSub17_0_10 : GridTree := .split 3 32 isoLeaf17_45 isoSub17_0_9
theorem isoSub17_0_10_ok : tree7 strictRay17 (1 : ℤ) ![0, 0, 0, 0] ![32, 32, 32, 64] isoSub17_0_10 := by
  change (![0, 0, 0, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![32, 32, 32, 64] : IV) (3 : I) ∧
    tree7 strictRay17 (1 : ℤ) ![0, 0, 0, 0] (Function.update ![32, 32, 32, 64] (3 : I) 32) isoLeaf17_45 ∧
    tree7 strictRay17 (1 : ℤ) (Function.update ![0, 0, 0, 0] (3 : I) 32) ![32, 32, 32, 64] isoSub17_0_9
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 32, 64] : IV) (3 : I) 32 = ![32, 32, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf17_45_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (3 : I) 32 = ![0, 0, 0, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub17_0_9_ok

def isoLeaf17_39 : GridTree := .leaf (some (5 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf17_39_ok : tree7 strictRay17 (1 : ℤ) ![0, 0, 32, 0] ![16, 16, 48, 32] isoLeaf17_39 := by
  change leaf7 strictRay17 (1 : ℤ) ![0, 0, 32, 0] ![16, 16, 48, 32] (some (5 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoLeaf17_38 : GridTree := .leaf (some (5 : M)) ![1, 1, 1, 0, 0, 1]
theorem isoLeaf17_38_ok : tree7 strictRay17 (1 : ℤ) ![0, 0, 48, 0] ![16, 16, 64, 32] isoLeaf17_38 := by
  change leaf7 strictRay17 (1 : ℤ) ![0, 0, 48, 0] ![16, 16, 64, 32] (some (5 : M)) ![1, 1, 1, 0, 0, 1]
  decide +kernel

def isoSub17_0_13 : GridTree := .split 2 48 isoLeaf17_39 isoLeaf17_38
theorem isoSub17_0_13_ok : tree7 strictRay17 (1 : ℤ) ![0, 0, 32, 0] ![16, 16, 64, 32] isoSub17_0_13 := by
  change (![0, 0, 32, 0] : IV) (2 : I) ≤ 48 ∧ 48 ≤ (![16, 16, 64, 32] : IV) (2 : I) ∧
    tree7 strictRay17 (1 : ℤ) ![0, 0, 32, 0] (Function.update ![16, 16, 64, 32] (2 : I) 48) isoLeaf17_39 ∧
    tree7 strictRay17 (1 : ℤ) (Function.update ![0, 0, 32, 0] (2 : I) 48) ![16, 16, 64, 32] isoLeaf17_38
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 16, 64, 32] : IV) (2 : I) 48 = ![16, 16, 48, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf17_39_ok
  · have eq : Function.update (![0, 0, 32, 0] : IV) (2 : I) 48 = ![0, 0, 48, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf17_38_ok

def isoLeaf17_37 : GridTree := .leaf (some (5 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf17_37_ok : tree7 strictRay17 (1 : ℤ) ![0, 16, 32, 0] ![16, 32, 64, 32] isoLeaf17_37 := by
  change leaf7 strictRay17 (1 : ℤ) ![0, 16, 32, 0] ![16, 32, 64, 32] (some (5 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoSub17_0_15 : GridTree := .split 1 16 isoSub17_0_13 isoLeaf17_37
theorem isoSub17_0_15_ok : tree7 strictRay17 (1 : ℤ) ![0, 0, 32, 0] ![16, 32, 64, 32] isoSub17_0_15 := by
  change (![0, 0, 32, 0] : IV) (1 : I) ≤ 16 ∧ 16 ≤ (![16, 32, 64, 32] : IV) (1 : I) ∧
    tree7 strictRay17 (1 : ℤ) ![0, 0, 32, 0] (Function.update ![16, 32, 64, 32] (1 : I) 16) isoSub17_0_13 ∧
    tree7 strictRay17 (1 : ℤ) (Function.update ![0, 0, 32, 0] (1 : I) 16) ![16, 32, 64, 32] isoLeaf17_37
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![16, 32, 64, 32] : IV) (1 : I) 16 = ![16, 16, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub17_0_13_ok
  · have eq : Function.update (![0, 0, 32, 0] : IV) (1 : I) 16 = ![0, 16, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf17_37_ok

def isoLeaf17_36 : GridTree := .leaf (some (5 : M)) ![0, 1, 1, 1, 1, 1]
theorem isoLeaf17_36_ok : tree7 strictRay17 (1 : ℤ) ![16, 0, 32, 0] ![32, 32, 64, 32] isoLeaf17_36 := by
  change leaf7 strictRay17 (1 : ℤ) ![16, 0, 32, 0] ![32, 32, 64, 32] (some (5 : M)) ![0, 1, 1, 1, 1, 1]
  decide +kernel

def isoSub17_0_17 : GridTree := .split 0 16 isoSub17_0_15 isoLeaf17_36
theorem isoSub17_0_17_ok : tree7 strictRay17 (1 : ℤ) ![0, 0, 32, 0] ![32, 32, 64, 32] isoSub17_0_17 := by
  change (![0, 0, 32, 0] : IV) (0 : I) ≤ 16 ∧ 16 ≤ (![32, 32, 64, 32] : IV) (0 : I) ∧
    tree7 strictRay17 (1 : ℤ) ![0, 0, 32, 0] (Function.update ![32, 32, 64, 32] (0 : I) 16) isoSub17_0_15 ∧
    tree7 strictRay17 (1 : ℤ) (Function.update ![0, 0, 32, 0] (0 : I) 16) ![32, 32, 64, 32] isoLeaf17_36
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 32] : IV) (0 : I) 16 = ![16, 32, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub17_0_15_ok
  · have eq : Function.update (![0, 0, 32, 0] : IV) (0 : I) 16 = ![16, 0, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf17_36_ok

def isoLeaf17_35 : GridTree := .leaf (some (5 : M)) ![1, 1, 1, 0, 0, 1]
theorem isoLeaf17_35_ok : tree7 strictRay17 (1 : ℤ) ![0, 0, 32, 32] ![32, 32, 64, 64] isoLeaf17_35 := by
  change leaf7 strictRay17 (1 : ℤ) ![0, 0, 32, 32] ![32, 32, 64, 64] (some (5 : M)) ![1, 1, 1, 0, 0, 1]
  decide +kernel

def isoSub17_0_19 : GridTree := .split 3 32 isoSub17_0_17 isoLeaf17_35
theorem isoSub17_0_19_ok : tree7 strictRay17 (1 : ℤ) ![0, 0, 32, 0] ![32, 32, 64, 64] isoSub17_0_19 := by
  change (![0, 0, 32, 0] : IV) (3 : I) ≤ 32 ∧ 32 ≤ (![32, 32, 64, 64] : IV) (3 : I) ∧
    tree7 strictRay17 (1 : ℤ) ![0, 0, 32, 0] (Function.update ![32, 32, 64, 64] (3 : I) 32) isoSub17_0_17 ∧
    tree7 strictRay17 (1 : ℤ) (Function.update ![0, 0, 32, 0] (3 : I) 32) ![32, 32, 64, 64] isoLeaf17_35
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 64] : IV) (3 : I) 32 = ![32, 32, 64, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub17_0_17_ok
  · have eq : Function.update (![0, 0, 32, 0] : IV) (3 : I) 32 = ![0, 0, 32, 32] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoLeaf17_35_ok

def isoSub17_0_20 : GridTree := .split 2 32 isoSub17_0_10 isoSub17_0_19
theorem isoSub17_0_20_ok : tree7 strictRay17 (1 : ℤ) ![0, 0, 0, 0] ![32, 32, 64, 64] isoSub17_0_20 := by
  change (![0, 0, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![32, 32, 64, 64] : IV) (2 : I) ∧
    tree7 strictRay17 (1 : ℤ) ![0, 0, 0, 0] (Function.update ![32, 32, 64, 64] (2 : I) 32) isoSub17_0_10 ∧
    tree7 strictRay17 (1 : ℤ) (Function.update ![0, 0, 0, 0] (2 : I) 32) ![32, 32, 64, 64] isoSub17_0_19
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 64] : IV) (2 : I) 32 = ![32, 32, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub17_0_10_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (2 : I) 32 = ![0, 0, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub17_0_19_ok

end MathProofs.ConcaveCoverage.Box
