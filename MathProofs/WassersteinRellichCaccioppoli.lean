import MathProofs.WassersteinRellichSmoothEpigraph

/-! Boundary Caccioppoli inequality on the same smooth epigraph.
The compact vector field φ² u ∇u has zero projected boundary flux. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure InnerProductSpace ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)

set_option maxHeartbeats 2350000 in
theorem caccioppoli_smooth_epigraph (i : Fin (d+1))
    {g : X → ℝ} {u φ : E → ℝ} (gs : ContDiff ℝ 2 g) (us : ContDiff ℝ 2 u)
    (ps : ContDiff ℝ 1 φ) (pc : HasCompactSupport φ)
    (zero_graph : ∀ y : X, u (rellichGraphPoint i g y) = 0)
    (harm : ∀ z ∈ rellichSmoothEpigraph i g ∩ tsupport φ, Δ u z = 0) :
    (∫ z in rellichSmoothEpigraph i g, φ z^2*‖gradient u z‖^2 ∂ℒ) ≤
      4*(∫ z in rellichSmoothEpigraph i g, u z^2*‖fderiv ℝ φ z‖^2 ∂ℒ) := by
  let D := rellichSmoothEpigraph i g
  let G := gradient u
  let f (z : E) := (φ z*φ z)*u z
  let F (z : E) := f z • G z
  have gS : ContDiff ℝ 1 G :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
      (us.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2))
  have uS : ContDiff ℝ 1 u := us.of_le (by norm_num)
  have fS : ContDiff ℝ 1 f := (ps.mul ps).mul uS
  have fC : HasCompactSupport f := ((pc.mul_right : HasCompactSupport (fun z ↦ φ z*φ z))).mul_right
  have Fs : ContDiff ℝ 1 F := fS.smul gS
  have Fc : HasCompactSupport F := fC.smul_right
  have J := rellichVerticalSplit_divergence_epigraph i gs Fs Fc
  have b0 (x : X) : F (rellichGraphPoint i g x) = 0 := by simp [F,f,zero_graph]
  have zero : (∫ z in D, sourceTraceDivergence F z ∂ℒ) = 0 := by
    rw [J]
    simp only [b0,inner_zero_left,integral_zero]
  have dF (z : E) (hz : z ∈ D) :
      sourceTraceDivergence F z =
        φ z^2*‖G z‖^2 + 2*φ z*u z*fderiv ℝ φ z (G z) := by
    have dP := ps.differentiable le_rfl z
    have dU := uS.differentiable le_rfl z
    rw [show sourceTraceDivergence F z = sourceTraceDivergence (fun x ↦ f x • G x) z from rfl,
      sourceTraceDivergence_smul (fS.differentiable le_rfl z) (gS.differentiable le_rfl z)]
    rw [show sourceTraceDivergence G z = Δ u z from sourceGradient_traceDivergence us.contDiffAt]
    have hzL : f z*Δ u z = 0 := by
      by_cases pS : z ∈ tsupport φ
      · rw [harm z ⟨hz,pS⟩,mul_zero]
      · simp [f,image_eq_zero_of_notMem_tsupport pS]
    rw [hzL,add_zero]
    have wG : fderiv ℝ u z (G z) = ‖G z‖^2 := by
      rw [← gradient_inner_eq_fderiv,show gradient u z = G z from rfl,real_inner_self_eq_norm_sq]
    change fderiv ℝ (fun x ↦ (fun y ↦ φ y*φ y) x*u x) z (G z) = _
    have dPP : DifferentiableAt ℝ (fun y ↦ φ y*φ y) z := dP.mul dP
    rw [fderiv_fun_mul dPP dU,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul,wG]
    rw [fderiv_fun_mul dP dP]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  let P (z : E) := (1/2:ℝ)*(φ z^2*‖G z‖^2)
  let Q (z : E) := 2*(u z^2*‖fderiv ℝ φ z‖^2)
  have bd (z : E) (hz : z ∈ D) : P z ≤ sourceTraceDivergence F z + Q z := by
    rw [dF z hz]
    have cd := (fderiv ℝ φ z).le_opNorm (G z)
    have I1 : |2*φ z*u z*fderiv ℝ φ z (G z)| ≤
        2*(|φ z| * ‖G z‖)*(|u z| * ‖fderiv ℝ φ z‖) := by
      simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      calc
        _ ≤ 2 * |φ z| * |u z| *(‖fderiv ℝ φ z‖*‖G z‖) :=
          mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using cd) (by positivity)
        _ = _ := by ring
    have I2 := neg_le_abs (2*φ z*u z*fderiv ℝ φ z (G z))
    have Q0 := sq_nonneg (|φ z| * ‖G z‖ - 2*(|u z| * ‖fderiv ℝ φ z‖))
    have sP : (|φ z| * ‖G z‖)^2 = φ z^2*‖G z‖^2 := by rw [mul_pow,sq_abs]
    have sQ : (|u z| * ‖fderiv ℝ φ z‖)^2 = u z^2*‖fderiv ℝ φ z‖^2 := by rw [mul_pow,sq_abs]
    dsimp [P,Q]
    nlinarith only [I1,I2,Q0,sP,sQ]
  have Dc : HasCompactSupport (sourceTraceDivergence F) := by
    apply Fc.isCompact.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    by_contra hn
    exact hz (by simp [sourceTraceDivergence,fderiv_of_notMem_tsupport ℝ hn])
  have Ds : Continuous (sourceTraceDivergence F) := by
    unfold sourceTraceDivergence
    apply continuous_finset_sum
    intro j _
    exact (((Fs.continuous_fderiv le_rfl).clm_apply continuous_const).inner continuous_const)
  have Di := Ds.integrable_of_hasCompactSupport Dc (μ:=ℒ)
  have Pi : Integrable P ℒ := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact continuous_const.mul ((ps.continuous.pow 2).mul (gS.continuous.norm.pow 2))
    · simp only [P,pow_two]
      have p2 : HasCompactSupport (fun z ↦ φ z*φ z) := pc.mul_right
      exact p2.mul_right.mul_left
  have Qi : Integrable Q ℒ := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact continuous_const.mul ((us.continuous.pow 2).mul ((ps.continuous_fderiv le_rfl).norm.pow 2))
    · simp only [Q,pow_two]
      have dC : HasCompactSupport (fun z : E ↦ ‖fderiv ℝ φ z‖) :=
        (pc.fderiv ℝ).comp_left (g:=norm) norm_zero
      have d2 : HasCompactSupport (fun z : E ↦ ‖fderiv ℝ φ z‖ * ‖fderiv ℝ φ z‖) := dC.mul_right
      exact d2.mul_left.mul_left
  have dm : MeasurableSet D := ((isOpen_lt (gs.continuous.comp continuous_fst) continuous_snd).preimage
    (rellichVerticalSplit i).symm.continuous).measurableSet
  have e := integral_mono_ae Pi.integrableOn (Di.integrableOn.add Qi.integrableOn)
    ((ae_restrict_mem dm).mono (fun x hx ↦ bd x hx))
  change (∫ x in D, P x ∂ℒ) ≤ (∫ x in D, sourceTraceDivergence F x+Q x ∂ℒ) at e
  rw [integral_add Di.integrableOn Qi.integrableOn,zero,zero_add] at e
  unfold P Q at e
  rw [integral_const_mul,integral_const_mul] at e
  linarith

#print axioms caccioppoli_smooth_epigraph
end
end WassersteinHarmonicMapUniqueness
