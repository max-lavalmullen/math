import MathProofs.ThreeWiseEquality.R17Part00
import MathProofs.ThreeWiseEquality.R17Part01
import MathProofs.ThreeWiseEquality.R17Part02
import MathProofs.ThreeWiseEquality.R17Part03

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def isoJoin17_0 : GridTree := .split 1 32 isoSub17_0_20 isoSub17_1_18
theorem isoJoin17_0_ok : tree7 strictRay17 (1 : ℤ) ![0, 0, 0, 0] ![32, 64, 64, 64] isoJoin17_0 := by
  change (![0, 0, 0, 0] : IV) (1 : I) ≤ 32 ∧ 32 ≤ (![32, 64, 64, 64] : IV) (1 : I) ∧
    tree7 strictRay17 (1 : ℤ) ![0, 0, 0, 0] (Function.update ![32, 64, 64, 64] (1 : I) 32) isoSub17_0_20 ∧
    tree7 strictRay17 (1 : ℤ) (Function.update ![0, 0, 0, 0] (1 : I) 32) ![32, 64, 64, 64] isoSub17_1_18
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 64] : IV) (1 : I) 32 = ![32, 32, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub17_0_20_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (1 : I) 32 = ![0, 32, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub17_1_18_ok

def isoJoin17_1 : GridTree := .split 1 32 isoSub17_2_22 isoSub17_3_24
theorem isoJoin17_1_ok : tree7 strictRay17 (1 : ℤ) ![32, 0, 0, 0] ![64, 64, 64, 64] isoJoin17_1 := by
  change (![32, 0, 0, 0] : IV) (1 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (1 : I) ∧
    tree7 strictRay17 (1 : ℤ) ![32, 0, 0, 0] (Function.update ![64, 64, 64, 64] (1 : I) 32) isoSub17_2_22 ∧
    tree7 strictRay17 (1 : ℤ) (Function.update ![32, 0, 0, 0] (1 : I) 32) ![64, 64, 64, 64] isoSub17_3_24
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (1 : I) 32 = ![64, 32, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub17_2_22_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (1 : I) 32 = ![32, 32, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoSub17_3_24_ok

def isoJoin17_2 : GridTree := .split 0 32 isoJoin17_0 isoJoin17_1
theorem isoJoin17_2_ok : tree7 strictRay17 (1 : ℤ) ![0, 0, 0, 0] ![64, 64, 64, 64] isoJoin17_2 := by
  change (![0, 0, 0, 0] : IV) (0 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (0 : I) ∧
    tree7 strictRay17 (1 : ℤ) ![0, 0, 0, 0] (Function.update ![64, 64, 64, 64] (0 : I) 32) isoJoin17_0 ∧
    tree7 strictRay17 (1 : ℤ) (Function.update ![0, 0, 0, 0] (0 : I) 32) ![64, 64, 64, 64] isoJoin17_1
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (0 : I) 32 = ![32, 64, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin17_0_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (0 : I) 32 = ![32, 0, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact isoJoin17_1_ok

def strictTree17 : GridTree := isoJoin17_2
theorem strictTree17_ok : tree7 strictRay17 (1 : ℤ) (fun _ => 0) (fun _ => 64) strictTree17 := by
  have h0 : (![0, 0, 0, 0] : IV) = fun _ => 0 := by funext q; fin_cases q <;> decide +kernel
  have h1 : (![64, 64, 64, 64] : IV) = fun _ => 64 := by funext q; fin_cases q <;> decide +kernel
  rw [←h0,←h1]
  exact isoJoin17_2_ok
#print axioms strictTree17_ok

end MathProofs.ConcaveCoverage.Box
