import MathProofs.CorrelationGapBlockGridActual
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem optimum_supported_on_dual_zeros {L:ℕ}(hL:0 < L)(z:Coeff)(q:Law (Ground 3 L))
    (hq:IsPI q (fun _=>1/3))(he:0<z.e)
    (H:∀i j k:ℕ,i≤L→j≤L→k≤L→0≤z.R i j k)
    (E:expect q coverage=exactGridValue L z)
    (S:Bundle (Ground 3 L))(hS:0 < q S):
    z.R (rawVec S 0) (rawVec S 1) (rawVec S 2)=0:=by
  have P:(L:ℝ)≠0:=by exact_mod_cast hL.ne'
  have A:expect q (fun T=>z.R (rawVec T 0) (rawVec T 1) (rawVec T 2))=0:=by
    rw [rawResidual_expect hL z q hq,E]
    unfold exactGridValue
    field_simp [P,he.ne'] <;> ring
  have N:∀ T:Bundle (Ground 3 L),0≤q T*z.R (rawVec T 0) (rawVec T 1) (rawVec T 2):=by
    intro T
    exact mul_nonneg (hq.nonneg T) (H _ _ _ (blockCount_le T 0) (blockCount_le T 1) (blockCount_le T 2))
  unfold expect at A
  have B: q S*z.R (rawVec S 0) (rawVec S 1) (rawVec S 2)=0:=
    (Finset.sum_eq_zero_iff_of_nonneg (fun T _=>N T)).mp A S (Finset.mem_univ _)
  exact (mul_eq_zero.mp B).resolve_left hS.ne'
#print axioms optimum_supported_on_dual_zeros
end
end MathProofs.CorrelationGapBlockGridReduction
