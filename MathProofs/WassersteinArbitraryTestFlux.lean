import MathProofs.WassersteinShrinkingRadialCutoff
import MathProofs.WassersteinFundamentalFluxAway

/-! Localizing a smooth test to a shrinking ball costs O(r) after
subtracting its value at the pole. This extends the exact radial
normalization to arbitrary compact smooth tests. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure InnerProductSpace
open scoped Topology ContDiff ENNReal InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "G" => (gradient (sourceFundamentalPotential (0:E)))

def fundamentalFluxConstant (d : ℕ) : ℝ :=
  fundamentalFluxFactor d*((d:ℝ)*(volume : Measure (SourceEuclidean d)).real (ball 0 1))

theorem fundamentalFluxConstant_pos (hd : 2 ≤ d) :
    0 < fundamentalFluxConstant d := by
  have hc : 0 < fundamentalFluxFactor d := by
    unfold fundamentalFluxFactor
    split
    · norm_num
    · have hn : 2 < d := by omega
      have hreal : (2:ℝ) < d := by exact_mod_cast hn
      linarith
  have hv : 0 < (ℒ : Measure E).real (ball 0 1) :=
    ENNReal.toReal_pos_iff.mpr ⟨isOpen_ball.measure_pos ℒ (nonempty_ball.mpr zero_lt_one),
      measure_ball_lt_top⟩
  have hn : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  unfold fundamentalFluxConstant
  positivity

def sourceFluxPair (ψ : E → ℝ) (x : E) : ℝ := inner ℝ (G x) (gradient ψ x)
def sourceFlux (ψ : E → ℝ) : ℝ := ∫ x, sourceFluxPair ψ x ∂ℒ

theorem norm_source_gradient_eq_fderiv (ψ : E → ℝ) (x : E) :
    ‖gradient ψ x‖ = ‖fderiv ℝ ψ x‖ := by
  unfold gradient
  exact (InnerProductSpace.toDual ℝ E).symm.norm_map _

theorem sourceFlux_gradient_aestronglyMeasurable (hd : 2 ≤ d) :
    AEStronglyMeasurable G ℒ := by
  have df : 0 < Module.finrank ℝ E := by rw [finrank_euclideanSpace_fin]; omega
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos df
  have nz : ∀ᵐ x : E ∂ℒ, x ≠ 0 := by
    apply ae_iff.mpr
    rw [show {x : E | ¬ x ≠ 0} = {0} by ext x; simp, measure_singleton]
  let f (x : E) : E := (-(fundamentalFluxFactor d)*‖x‖^(-(d:ℝ))) • x
  have fm : Measurable f := by
    unfold f
    fun_prop
  apply fm.aestronglyMeasurable.congr
  filter_upwards [nz] with x h
  simpa only [f,sub_zero] using (sourceFundamentalPotential_gradient (x:=x) (z:=0) h).symm

theorem sourceFluxPair_integrable (hd : 2 ≤ d) {ψ : E → ℝ}
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) : Integrable (sourceFluxPair ψ) ℒ := by
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_closedBall (0:E)).mp hc.isBounded
  let r := |R|+1
  have pr : 0 < r := by dsimp [r]; positivity
  have sub : tsupport ψ ⊆ ball (0:E) r :=
    hR.trans (closedBall_subset_ball (by dsimp [r]; linarith [le_abs_self R]))
  have gp := gradient_contDiff_supported hs hc
  obtain ⟨M,hM⟩ := gp.2.exists_bound_of_continuous gp.1
  have gm : AEStronglyMeasurable G ((ℒ).restrict (ball 0 r)) :=
    (sourceFlux_gradient_aestronglyMeasurable hd).mono_measure Measure.restrict_le_self
  have i : IntegrableOn (sourceFluxPair ψ) (ball 0 r) ℒ := by
    apply ((sourceFundamentalPotential_gradient_integrable_on_ball_at_zero hd pr).const_mul M).mono'
      (gm.inner gp.1.aestronglyMeasurable)
    exact Eventually.of_forall fun x ↦ (norm_inner_le_norm _ _).trans (by
      rw [mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _))
  have iz (x : E) (hx : x ∉ ball (0:E) r) : sourceFluxPair ψ x = 0 := by
    simp [sourceFluxPair,gradient,fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (sub h))]
  have eq : (ball (0:E) r).indicator (sourceFluxPair ψ) = sourceFluxPair ψ := by
    funext x
    by_cases hx : x ∈ ball (0:E) r
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx,iz x hx]
  rw [← eq]
  exact (integrable_indicator_iff isOpen_ball.measurableSet).mpr i

theorem sourceFlux_add (hd : 2 ≤ d) {u v : E → ℝ}
    (us : ContDiff ℝ ∞ u) (uc : HasCompactSupport u)
    (vs : ContDiff ℝ ∞ v) (vc : HasCompactSupport v) :
    sourceFlux (u+v) = sourceFlux u + sourceFlux v := by
  have eq (x : E) : sourceFluxPair (u+v) x = sourceFluxPair u x + sourceFluxPair v x := by
    unfold sourceFluxPair gradient
    rw [fderiv_add (us.differentiable (by simp) x) (vs.differentiable (by simp) x),
      map_add,inner_add_right]
  unfold sourceFlux
  simp_rw [eq]
  exact integral_add (sourceFluxPair_integrable hd us uc) (sourceFluxPair_integrable hd vs vc)

theorem sourceFlux_const_mul (c : ℝ) {v : E → ℝ}
    (vs : ContDiff ℝ ∞ v) : sourceFlux (fun x ↦ c*v x) = c*sourceFlux v := by
  have eq (x : E) : sourceFluxPair (fun y ↦ c*v y) x = c*sourceFluxPair v x := by
    unfold sourceFluxPair gradient
    rw [fderiv_const_mul (vs.differentiable (by simp) x) c, map_smul, real_inner_smul_right]
  unfold sourceFlux
  simp_rw [eq]
  exact integral_const_mul c _

theorem sourceFlux_small_support_bound (hd : 2 ≤ d) {v : E → ℝ}
    (_hs : ContDiff ℝ ∞ v) {r M : ℝ} (hr : 0 < r)
    (sub : tsupport v ⊆ ball (0:E) r)
    (hM : ∀ x ∈ ball (0:E) r, ‖fderiv ℝ v x‖ ≤ M) :
    |sourceFlux v| ≤ M*(fundamentalFluxConstant d*r) := by
  have iz (x : E) (hx : x ∉ ball (0:E) r) : sourceFluxPair v x = 0 := by
    simp [sourceFluxPair,gradient,fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (sub h))]
  unfold sourceFlux
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero iz, ← Real.norm_eq_abs]
  have dom := (sourceFundamentalPotential_gradient_integrable_on_ball_at_zero hd hr).const_mul M
  calc
    _ ≤ ∫ x in ball (0:E) r, M*‖G x‖ ∂ℒ := by
      apply norm_integral_le_of_norm_le dom
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
      apply (norm_inner_le_norm _ _).trans
      rw [norm_source_gradient_eq_fderiv v x,mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM x hx) (norm_nonneg _)
    _ = _ := by
      rw [integral_const_mul, sourceFundamentalPotential_gradient_ball_mass_at_zero hd hr]
      unfold fundamentalFluxConstant
      ring

set_option maxHeartbeats 1800000 in
theorem sourceFundamentalPotential_arbitrary_test_flux_at_zero (hd : 2 ≤ d)
    {ψ : E → ℝ} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    sourceFlux ψ = fundamentalFluxConstant d*ψ 0 := by
  obtain ⟨A,hA,bdA⟩ := shrinkingRadialCutoff_fderiv_bound (d:=d)
  obtain ⟨B,bdB⟩ := (hc.fderiv (𝕜:=ℝ)).exists_bound_of_continuous (hs.continuous_fderiv (by simp))
  have hB : 0 ≤ B := (norm_nonneg _).trans (bdB 0)
  have lip := lipschitzWith_of_nnnorm_fderiv_le (C:=⟨B,hB⟩) (hs.differentiable (by simp))
    (fun x ↦ bdB x)
  have eBound : ∀ r > (0:ℝ), |sourceFlux ψ - fundamentalFluxConstant d*ψ 0| ≤
      (B+A*B)*(fundamentalFluxConstant d*r) := by
    intro r hr
    let χ := shrinkingRadialCutoff (d:=d) r
    let u (x : E) := ψ 0 * χ x
    let v (x : E) := χ x * (ψ x-ψ 0)
    let w (x : E) := (1-χ x) * ψ x
    have χs := shrinkingRadialCutoff_smooth (d:=d) r
    obtain ⟨χc,χsub⟩ := shrinkingRadialCutoff_support (d:=d) hr
    have χone := shrinkingRadialCutoff_eventually_one (d:=d) hr
    have us : ContDiff ℝ ∞ u := contDiff_const.mul χs
    have uc : HasCompactSupport u := χc.mul_left
    have vs : ContDiff ℝ ∞ v := χs.mul (hs.sub contDiff_const)
    have vc : HasCompactSupport v := χc.mul_right
    have ws : ContDiff ℝ ∞ w := (contDiff_const.sub χs).mul hs
    have wc : HasCompactSupport w := hc.mul_left
    have wa : (0:E) ∉ tsupport w := by
      apply notMem_tsupport_iff_eventuallyEq.mpr
      filter_upwards [χone] with x hx
      simp [w,show χ x = 1 from hx]
    have eq : ψ = (u+v)+w := by
      funext x
      change ψ x = ψ 0*χ x+χ x*(ψ x-ψ 0)+(1-χ x)*ψ x
      ring
    have rad : sourceFlux χ = fundamentalFluxConstant d := by
      change (∫ x : E, inner ℝ (G x) (gradient (fun y : E ↦ shrinkingRadialProfile r (‖y‖^2)) x) ∂ℒ) = _
      rw [sourceFundamentalPotential_radial_cutoff_flux hd (shrinkingRadialProfile_smooth r) hr
        (fun t ht ↦ shrinkingRadialProfile_off hr ht), shrinkingRadialProfile_zero_value, mul_one]
      rfl
    have lin : sourceFlux ψ = fundamentalFluxConstant d*ψ 0 + sourceFlux v := by
      calc
        sourceFlux ψ = sourceFlux ((u+v)+w) := congrArg sourceFlux eq
        _ = sourceFlux (u+v) + sourceFlux w := sourceFlux_add hd (u:=u+v) (v:=w)
          (us.add vs) (uc.add vc) ws wc
        _ = _ := by
          rw [sourceFlux_add hd us uc vs vc, show sourceFlux w = 0 from
            sourceFundamentalPotential_off_pole_flux_zero 0 ws wc wa,
            add_zero, show sourceFlux u = ψ 0 * sourceFlux χ from sourceFlux_const_mul _ χs, rad,mul_comm (ψ 0)]
    rw [lin,add_sub_cancel_left]
    apply sourceFlux_small_support_bound hd vs hr
    · exact (tsupport_mul_subset_left (f:=χ) (g:=fun x ↦ ψ x-ψ 0)).trans χsub
    · intro x hx
      have hx' : ‖x‖ ≤ r := (by simpa only [mem_ball,dist_zero_right] using hx : ‖x‖ < r).le
      have dv : |ψ x-ψ 0| ≤ B*r := by
        have H := lip.dist_le_mul x 0
        rw [Real.dist_eq,dist_zero_right] at H
        exact H.trans (mul_le_mul_of_nonneg_left hx' hB)
      unfold v
      rw [fderiv_fun_mul (χs.differentiable (by simp) x)
        ((hs.sub contDiff_const).differentiable (by simp) x),fderiv_sub_const]
      calc
        _ ≤ ‖χ x • fderiv ℝ ψ x‖ + ‖(ψ x-ψ 0) • fderiv ℝ χ x‖ := norm_add_le _ _
        _ ≤ 1*B + (B*r)*(A/r) := by
          simp only [norm_smul,Real.norm_eq_abs]
          exact add_le_add (mul_le_mul (shrinkingRadialCutoff_abs_le_one x) (bdB x) (norm_nonneg _) zero_le_one)
            (mul_le_mul dv (bdA r hr x) (norm_nonneg _) (mul_nonneg hB hr.le))
        _ = _ := by field_simp [hr.ne']; ring
  have hzero : |sourceFlux ψ - fundamentalFluxConstant d*ψ 0| ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨r,hr,small⟩ := exists_pos_mul_lt hε ((B+A*B)*fundamentalFluxConstant d)
    have eq : (B+A*B)*(fundamentalFluxConstant d*r) =
        ((B+A*B)*fundamentalFluxConstant d)*r := by ring
    rw [zero_add]
    exact (eBound r hr).trans (eq.trans_le small.le)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))

#print axioms sourceFundamentalPotential_arbitrary_test_flux_at_zero
end
end WassersteinHarmonicMapUniqueness
