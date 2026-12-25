import MathProofs.CorrelationGapBlockGridOpt19
import MathProofs.CorrelationGapBlockGridBridgeCore
namespace MathProofs.CorrelationGapBlockGridReduction.Case19
open MathProofs.CorrelationGapBlockThreeExactDual
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapBlockThreeLattice
open MathProofs.CorrelationGapBlockThreeSharp
open Finset
noncomputable section
set_option maxHeartbeats 3000000
theorem old_det (n:ℕ):
    determinant (periodR 19) (periodT 19 (n+2)) (periodDelta 19)=
    -(coeff n).e/(size n:ℝ)^4:=by
  simp [determinant,Bg,Bh,Ag,Ah,kg,kh,sg,sh,a,sqA,crossA,periodR,periodT,periodSize,periodDelta,periodOffset,
    sq3,cross3,lowOffset,highOffset,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,coeff,size]
  push_cast
  have P:(82+21*(n:ℝ))≠0:=by positivity
  field_simp [P]
  ring
theorem size_same (n:ℕ):periodSize 19 (n+2)=size n:=by
  simp [periodSize,size] <;> omega
theorem counts_same (n:ℕ):exactCounts 19 (n+2)=counts n:=by
  funext v i
  fin_cases v <;> fin_cases i <;>
    simp [exactCounts,counts,periodSize,periodR,periodN,periodCount,periodOffset,lowCounts,highCounts,
      size,center,active,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> omega
theorem prior_value (n:ℕ):exactValue 19 (n+2)=exactGridValue (size n) (coeff n):=by
  have C:=cert n
  have M:=moments n
  have H:RawMassCert (size n) (counts n) (weights n) (mass n):=by
    refine ⟨?_,counts_le n,weight_nonneg n,mass_positive n,M.1,M.2.1,M.2.2.1,M.2.2.2⟩
    unfold size;omega
  have P:(size n:ℝ)≠0:=by unfold size;positivity
  have D:determinant (periodR 19) (periodT 19 (n+2)) (periodDelta 19)≠0:=by
    rw [old_det]
    exact div_ne_zero (neg_ne_zero.mpr C.epos.ne') (pow_ne_zero _ P)
  have Z:=zeros n
  rw [←size_same n,←counts_same n] at H
  rw [←counts_same n] at Z
  have B:=old_value_from_mass 19 (n+2) (coeff n) (weights n) (mass n) C.epos D H Z
  rw [size_same n] at B
  exact B
#print axioms prior_value
end
end MathProofs.CorrelationGapBlockGridReduction.Case19
