import MathProofs.CorrelationGapBlockGridOpt00
import MathProofs.CorrelationGapBlockGridOpt01
import MathProofs.CorrelationGapBlockGridOpt02
import MathProofs.CorrelationGapBlockGridOpt03
import MathProofs.CorrelationGapBlockGridOpt04
import MathProofs.CorrelationGapBlockGridOpt05
import MathProofs.CorrelationGapBlockGridOpt06
import MathProofs.CorrelationGapBlockGridOpt07
import MathProofs.CorrelationGapBlockGridOpt08
import MathProofs.CorrelationGapBlockGridOpt09
import MathProofs.CorrelationGapBlockGridOpt10
import MathProofs.CorrelationGapBlockGridOpt11
import MathProofs.CorrelationGapBlockGridOpt12
import MathProofs.CorrelationGapBlockGridOpt13
import MathProofs.CorrelationGapBlockGridOpt14
import MathProofs.CorrelationGapBlockGridOpt15
import MathProofs.CorrelationGapBlockGridOpt16
import MathProofs.CorrelationGapBlockGridOpt17
import MathProofs.CorrelationGapBlockGridOpt18
import MathProofs.CorrelationGapBlockGridOpt19
import MathProofs.CorrelationGapBlockGridOpt20
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
noncomputable section
set_option maxHeartbeats 1500000
def base (u:Fin 21):ℕ:=![84,85,86,87,88,89,90,91,92,72,73,74,75,76,77,78,79,80,81,82,83] u
def largeCoeff (u:Fin 21)(n:ℕ):Coeff:=![Case00.coeff n,Case01.coeff n,Case02.coeff n,Case03.coeff n,Case04.coeff n,Case05.coeff n,Case06.coeff n,Case07.coeff n,Case08.coeff n,Case09.coeff n,Case10.coeff n,Case11.coeff n,Case12.coeff n,Case13.coeff n,Case14.coeff n,Case15.coeff n,Case16.coeff n,Case17.coeff n,Case18.coeff n,Case19.coeff n,Case20.coeff n] u
def largeValue (L:ℕ):ℝ:=
  let u:Fin 21:=⟨L%21,Nat.mod_lt _ (by decide)⟩
  exactGridValue L (largeCoeff u ((L-base u)/21))
theorem base_optimum (u:Fin 21)(n:ℕ):threeOpt (base u+21*n)=exactGridValue (base u+21*n) (largeCoeff u n):=by
  fin_cases u
  · exact Case00.optimum n
  · exact Case01.optimum n
  · exact Case02.optimum n
  · exact Case03.optimum n
  · exact Case04.optimum n
  · exact Case05.optimum n
  · exact Case06.optimum n
  · exact Case07.optimum n
  · exact Case08.optimum n
  · exact Case09.optimum n
  · exact Case10.optimum n
  · exact Case11.optimum n
  · exact Case12.optimum n
  · exact Case13.optimum n
  · exact Case14.optimum n
  · exact Case15.optimum n
  · exact Case16.optimum n
  · exact Case17.optimum n
  · exact Case18.optimum n
  · exact Case19.optimum n
  · exact Case20.optimum n

theorem size_aligned_of_residue (L:ℕ)(hL:72≤L)(u:Fin 21)(U:u.val=L%21):
    base u+21*((L-base u)/21)=L:=by
  fin_cases u <;> simp [base] at U ⊢ <;> omega
theorem large_size_aligned (L:ℕ)(hL:72≤L):
    let u:Fin 21:=⟨L%21,Nat.mod_lt _ (by decide)⟩
    base u+21*((L-base u)/21)=L:=
  size_aligned_of_residue L hL _ rfl
theorem exact_threshold72 (L:ℕ)(hL:72≤L):threeOpt L=largeValue L:=by
  let u:Fin 21:=⟨L%21,Nat.mod_lt _ (by decide)⟩
  have E:base u+21*((L-base u)/21)=L:=large_size_aligned L hL
  have H:=base_optimum u ((L-base u)/21)
  rw [E] at H
  exact H
#print axioms exact_threshold72
end
end MathProofs.CorrelationGapBlockGridReduction
