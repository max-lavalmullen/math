import MathProofs.CorrelationGapTwoSureAffineEqualGridAxis
namespace MathProofs.TwoSureAffineEnvelope
open Set
noncomputable section
set_option maxHeartbeats 0

theorem tri_strict (a b:ℕ)(H:a < b):countTri a < countTri b:=by
  have A:(a:ℝ) < (b:ℝ):=by exact_mod_cast H
  unfold countTri
  nlinarith only [mul_pos (sub_pos.mpr A) (show 0 < (a:ℝ)+(b:ℝ)+1 by positivity)]

theorem lower_threshold_close (k p p':ℕ)(P:p ≤ k)(P':p' ≤ k)(r:ℝ)
    (L:countTri (k-p) ≤ r*countNorm k)(U:r*countNorm k ≤ countTri (k-p+1))
    (L':countTri (k-p') ≤ r*countNorm k)(U':r*countNorm k ≤ countTri (k-p'+1)):
    p ≤ p'+1 ∧ p' ≤ p+1:=by
  constructor
  · by_contra H
    have A:k-p+1 < k-p':=by omega
    have B:=tri_strict _ _ A
    linarith only [B,L',U]
  · by_contra H
    have A:k-p'+1 < k-p:=by omega
    have B:=tri_strict _ _ A
    linarith only [B,L,U']

theorem gap_axis_strictAnti (k lo:ℕ)(L:3*k ≤ 4*lo)(r:ℝ)(R:0 ≤ r)(R1:r ≤ 1):
    StrictAntiOn (fun q=>gapStep k q r) (Icc lo k):=by
  apply strictAntiOn_of_succ_lt ordConnected_Icc
  intro a _ A B
  change lo ≤ a ∧ a ≤ k at A
  change lo ≤ a+1 ∧ a+1 ≤ k at B
  change gapStep k (a+1) r < gapStep k a r
  exact gap_step_strict k a (by omega) (by omega) r R R1

theorem gap_threshold_close (k lo q q':ℕ)(L:3*k ≤ 4*lo)
    (Q:lo < q)(QK:q ≤ k)(Q':lo < q')(QK':q' ≤ k)(r:ℝ)(R:0 ≤ r)(R1:r ≤ 1)
    (H:gapStep k q r ≤ 0)(J:0 ≤ gapStep k (q-1) r)
    (H':gapStep k q' r ≤ 0)(J':0 ≤ gapStep k (q'-1) r):
    q ≤ q'+1 ∧ q' ≤ q+1:=by
  have A:=gap_axis_strictAnti k lo L r R R1
  constructor
  · by_contra N
    have E:q'<q-1:=by omega
    have B:=A (show q'∈Icc lo k from ⟨Q'.le,QK'⟩)
      (show q-1∈Icc lo k from ⟨by omega,by omega⟩) E
    linarith only [B,H',J]
  · by_contra N
    have E:q < q'-1:=by omega
    have B:=A (show q∈Icc lo k from ⟨Q.le,QK⟩)
      (show q'-1∈Icc lo k from ⟨by omega,by omega⟩) E
    linarith only [B,H,J']

#print axioms lower_threshold_close
#print axioms gap_threshold_close
end
end MathProofs.TwoSureAffineEnvelope
