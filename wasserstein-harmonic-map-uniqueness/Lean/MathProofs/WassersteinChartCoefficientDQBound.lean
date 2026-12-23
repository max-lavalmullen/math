import MathProofs.WassersteinCanonicalGreenFlatDirichlet
import MathProofs.WassersteinFlatChartGeometry

/-! The exact chart coefficient has a uniform normalized difference
bound when the graph height has bounded first and second derivatives. -/
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff InnerProductSpace NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)

theorem chart_energy_pair_sub_bound {P Q : E →L[ℝ] E} {B : ℝ}
    (p : ‖P‖ ≤ B) (q : ‖Q‖ ≤ B) :
    ‖P.comp P.adjoint - Q.comp Q.adjoint‖ ≤ (2*B)*‖P-Q‖ := by
  have h : P.comp P.adjoint - Q.comp Q.adjoint =
      (P-Q).comp P.adjoint + Q.comp (P-Q).adjoint := by
    ext1 x
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply,map_sub]
    abel
  rw [h]
  refine (norm_add_le _ _).trans ?_
  have j := ContinuousLinearMap.opNorm_comp_le (P-Q) P.adjoint
  have k := ContinuousLinearMap.opNorm_comp_le Q (P-Q).adjoint
  have j' : ‖(P-Q).comp P.adjoint‖ ≤ ‖P-Q‖*B := j.trans
    (mul_le_mul_of_nonneg_left (by simpa using p) (norm_nonneg _))
  have k' : ‖Q.comp (P-Q).adjoint‖ ≤ B*‖P-Q‖ := k.trans
    (by
      have n : ‖(P-Q).adjoint‖ = ‖P-Q‖ := (ContinuousLinearMap.adjoint (𝕜 := ℝ)).norm_map _
      rw [n]
      exact mul_le_mul_of_nonneg_right q (norm_nonneg (P-Q)))
  linarith only [j',k']

theorem graphRankOne_difference_bound (i : Fin (d+1)) {g : X → ℝ} {M : ℝ≥0}
    (h : LipschitzWith M (fderiv ℝ g)) (x y : E) :
    ‖euclideanGraphRankOne i g y - euclideanGraphRankOne i g x‖ ≤
      (M * ‖graphHorizontal i‖^2 * ‖graphVertical i‖) * ‖y-x‖ := by
  let H := graphHorizontal i
  let v := graphVertical i
  let T := fderiv ℝ g (H y) - fderiv ℝ g (H x)
  have J : euclideanGraphRankOne i g y - euclideanGraphRankOne i g x = (T.comp H).smulRight v := by
    ext1 w
    simp [euclideanGraphRankOne,H,T,v,sub_smul]
  have hd : ‖T‖ ≤ M * ‖H (y-x)‖ := by
    simpa only [T,dist_eq_norm,map_sub] using h.dist_le_mul (H y) (H x)
  have hh := H.le_opNorm (y-x)
  have A : ‖T‖ ≤ M * (‖H‖ * ‖y-x‖) := hd.trans (mul_le_mul_of_nonneg_left hh M.coe_nonneg)
  rw [J,ContinuousLinearMap.norm_smulRight_apply]
  calc
    _ ≤ (‖T‖ * ‖H‖)*‖v‖ := mul_le_mul_of_nonneg_right
      (ContinuousLinearMap.opNorm_comp_le T H) (norm_nonneg _)
    _ ≤ (M * (‖H‖ * ‖y-x‖) * ‖H‖)*‖v‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right A (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

theorem chartCoefficient_diff_bound (i : Fin (d+1)) {g : X → ℝ}
    (gs : ContDiff ℝ ∞ g) {M : ℝ≥0}
    (h : LipschitzWith M (fderiv ℝ g)) {B : ℝ} (B0 : 0 ≤ B)
    (bi : ∀ x, ‖fderiv ℝ ((euclideanGraphChart i g gs.continuous).symm : E → E) x‖ ≤ B)
    (x y : E) :
    let C := euclideanGraphChart i g gs.continuous
    ‖chartEnergyCoefficient C y - chartEnergyCoefficient C x‖ ≤
      ((2*B)*(M * ‖graphHorizontal i‖^2 * ‖graphVertical i‖)) * ‖y-x‖ := by
  let C := euclideanGraphChart i g gs.continuous
  let L (w : E) := fderiv ℝ C.symm (C w)
  change ‖(L y).comp (L y).adjoint - (L x).comp (L x).adjoint‖ ≤ _
  have eq : L y-L x = -(euclideanGraphRankOne i g y - euclideanGraphRankOne i g x) := by
    dsimp [L,C]
    rw [euclideanGraphChart_inverse_derivative_at_image i gs y,
      euclideanGraphChart_inverse_derivative_at_image i gs x]
    abel
  have br := chart_energy_pair_sub_bound (bi (C y)) (bi (C x))
  rw [show fderiv ℝ C.symm (C y) = L y by rfl,show fderiv ℝ C.symm (C x) = L x by rfl] at br
  rw [eq,norm_neg] at br
  refine br.trans ((mul_le_mul_of_nonneg_left (graphRankOne_difference_bound i h x y)
    (show 0 ≤ 2*B by positivity)).trans_eq ?_)
  ring

#print axioms chartCoefficient_diff_bound
end
end WassersteinHarmonicMapUniqueness
