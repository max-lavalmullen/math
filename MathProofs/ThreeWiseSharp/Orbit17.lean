import MathProofs.ThreeWiseSharp.R17Part00
import MathProofs.ThreeWiseSharp.R17Part01
import MathProofs.ThreeWiseSharp.R17Part02
import MathProofs.ThreeWiseSharp.R17Part03
import MathProofs.ThreeWiseSharp.R17Part04

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpJoin17_0 : GridTree := .split 2 32 sharpSub17_0_22 sharpSub17_1_20
theorem sharpJoin17_0_ok : tree19 sharpRay17 (1 : ℤ) ![0, 0, 0, 0] ![32, 32, 64, 64] sharpJoin17_0 := by
  change (![0, 0, 0, 0] : IV) (2 : I) ≤ 32 ∧ 32 ≤ (![32, 32, 64, 64] : IV) (2 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![0, 0, 0, 0] (Function.update ![32, 32, 64, 64] (2 : I) 32) sharpSub17_0_22 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![0, 0, 0, 0] (2 : I) 32) ![32, 32, 64, 64] sharpSub17_1_20
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 32, 64, 64] : IV) (2 : I) 32 = ![32, 32, 32, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_0_22_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (2 : I) 32 = ![0, 0, 32, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_1_20_ok

def sharpJoin17_1 : GridTree := .split 1 32 sharpJoin17_0 sharpSub17_2_22
theorem sharpJoin17_1_ok : tree19 sharpRay17 (1 : ℤ) ![0, 0, 0, 0] ![32, 64, 64, 64] sharpJoin17_1 := by
  change (![0, 0, 0, 0] : IV) (1 : I) ≤ 32 ∧ 32 ≤ (![32, 64, 64, 64] : IV) (1 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![0, 0, 0, 0] (Function.update ![32, 64, 64, 64] (1 : I) 32) sharpJoin17_0 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![0, 0, 0, 0] (1 : I) 32) ![32, 64, 64, 64] sharpSub17_2_22
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![32, 64, 64, 64] : IV) (1 : I) 32 = ![32, 32, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin17_0_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (1 : I) 32 = ![0, 32, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_2_22_ok

def sharpJoin17_2 : GridTree := .split 1 32 sharpSub17_3_26 sharpSub17_4_24
theorem sharpJoin17_2_ok : tree19 sharpRay17 (1 : ℤ) ![32, 0, 0, 0] ![64, 64, 64, 64] sharpJoin17_2 := by
  change (![32, 0, 0, 0] : IV) (1 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (1 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![32, 0, 0, 0] (Function.update ![64, 64, 64, 64] (1 : I) 32) sharpSub17_3_26 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![32, 0, 0, 0] (1 : I) 32) ![64, 64, 64, 64] sharpSub17_4_24
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (1 : I) 32 = ![64, 32, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_3_26_ok
  · have eq : Function.update (![32, 0, 0, 0] : IV) (1 : I) 32 = ![32, 32, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpSub17_4_24_ok

def sharpJoin17_3 : GridTree := .split 0 32 sharpJoin17_1 sharpJoin17_2
theorem sharpJoin17_3_ok : tree19 sharpRay17 (1 : ℤ) ![0, 0, 0, 0] ![64, 64, 64, 64] sharpJoin17_3 := by
  change (![0, 0, 0, 0] : IV) (0 : I) ≤ 32 ∧ 32 ≤ (![64, 64, 64, 64] : IV) (0 : I) ∧
    tree19 sharpRay17 (1 : ℤ) ![0, 0, 0, 0] (Function.update ![64, 64, 64, 64] (0 : I) 32) sharpJoin17_1 ∧
    tree19 sharpRay17 (1 : ℤ) (Function.update ![0, 0, 0, 0] (0 : I) 32) ![64, 64, 64, 64] sharpJoin17_2
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have eq : Function.update (![64, 64, 64, 64] : IV) (0 : I) 32 = ![32, 64, 64, 64] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin17_1_ok
  · have eq : Function.update (![0, 0, 0, 0] : IV) (0 : I) 32 = ![32, 0, 0, 0] := by
      funext q
      fin_cases q <;> decide +kernel
    rw [eq]
    exact sharpJoin17_2_ok

def sharpTree17 : GridTree := sharpJoin17_3
theorem sharpTree17_ok : tree19 sharpRay17 (1 : ℤ) (fun _ => 0) (fun _ => 64) sharpTree17 := by
  have h0 : (![0, 0, 0, 0] : IV) = fun _ => 0 := by funext q; fin_cases q <;> decide +kernel
  have h1 : (![64, 64, 64, 64] : IV) = fun _ => 64 := by funext q; fin_cases q <;> decide +kernel
  rw [←h0,←h1]
  exact sharpJoin17_3_ok
#print axioms sharpTree17_ok

end MathProofs.ConcaveCoverage.Box
