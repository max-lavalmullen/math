import MathProofs.CorrelationGapTwoSureAffineEqualGridClose
import MathProofs.CorrelationGapDiffuseSureEqualGridThresholdActual
namespace MathProofs.DiffuseTwoSure
open Finset MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
variable {ι:Type*} [DecidableEq ι]

/-- Every two global maximizing lattice points differ by at most one
grid step on each axis, so there are at most four maximizing grid points. -/
theorem actual_grid_maximizers_close (S:Finset ι)(K:1000 ≤ S.card)(l:ℝ)
    (lo:lambdaLower < l)(hi:l < lambdaUpper)(root:objective l=0)
    (M:4*Real.sqrt (1/(S.card:ℝ)) < min (outsideGap l) (strongGap l*(1/100)^2))
    (p q a b:ℕ)
    (MAX:∀u v:ℝ,0 ≤ u → u ≤ v → equalLoss S u v ≤ 
      equalLoss S ((p:ℝ)/(S.card:ℝ)) (((p:ℝ)+(q:ℝ)/2)/(S.card:ℝ)))
    (MAX':∀u v:ℝ,0 ≤ u → u ≤ v → equalLoss S u v ≤ 
      equalLoss S ((a:ℝ)/(S.card:ℝ)) (((a:ℝ)+(b:ℝ)/2)/(S.card:ℝ))):
    p ≤ a+1 ∧ a ≤ p+1 ∧ q ≤ b+1 ∧ b ≤ q+1:=by
  let k:ℝ:=S.card
  have K0:0 < S.card:=by omega
  have KP:0 < k:=by dsimp [k];exact_mod_cast K0
  have P0:0 ≤ (p:ℝ)/k:=by positivity
  have PV:(p:ℝ)/k ≤ ((p:ℝ)+(q:ℝ)/2)/k:=by
    apply div_le_div_of_nonneg_right _ KP.le
    have H:0 ≤ (q:ℝ)/2:=by positivity
    linarith only [H]
  have A0:0 ≤ (a:ℝ)/k:=by positivity
  have AV:(a:ℝ)/k ≤ ((a:ℝ)+(b:ℝ)/2)/k:=by
    apply div_le_div_of_nonneg_right _ KP.le
    have H:0 ≤ (b:ℝ)/2:=by positivity
    linarith only [H]
  let r:=equalLoss S ((p:ℝ)/k) (((p:ℝ)+(q:ℝ)/2)/k)
  have EQ:equalLoss S ((a:ℝ)/k) (((a:ℝ)+(b:ℝ)/2)/k)=r:=
    le_antisymm (MAX _ _ A0 AV) (MAX' _ _ P0 PV)
  have H:=actual_grid_threshold S K l lo hi root M p q MAX
  have H':=actual_grid_threshold S K l lo hi root M a b MAX'
  dsimp only at H H'
  change 0 < p ∧ p < S.card ∧ gridLo S.card < q ∧ q < S.card ∧
    countTri (S.card-p) ≤ r*countNorm S.card ∧ r*countNorm S.card ≤ countTri (S.card-p+1) ∧
    gapStep S.card q r ≤ 0 ∧ 0 ≤ gapStep S.card (q-1) r at H
  rw [EQ] at H'
  obtain ⟨P,PH,Q,QH,L,U,G,J⟩:=H
  obtain ⟨A,AH,B,BH,L',U',G',J'⟩:=H'
  have R:=equal_loss_unit_bounds S K0 ((p:ℝ)/k) (((p:ℝ)+(q:ℝ)/2)/k)
  have H1:=lower_threshold_close S.card p a PH.le AH.le r L U L' U'
  have H2:=gap_threshold_close S.card (gridLo S.card) q b (gridLo_spec _) Q QH.le B BH.le r R.1 R.2 G J G' J'
  exact ⟨H1.1,H1.2,H2.1,H2.2⟩

#print axioms actual_grid_maximizers_close
end
end MathProofs.DiffuseTwoSure
