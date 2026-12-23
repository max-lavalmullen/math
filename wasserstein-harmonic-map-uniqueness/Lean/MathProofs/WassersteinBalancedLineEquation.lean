import MathProofs.WassersteinSmoothedLineContinuity
import MathProofs.WassersteinPhaseSmoothDrift
import MathProofs.WassersteinRegularizedWeakEquation

/-! Compatibility of the actual kernel convolution, its divergence, and the
stationary positive floor.  The floor adds no term to time or momentum. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Function
open scoped ENNReal ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1600000
variable {q : ℕ}
local notation "Y" => Coord q
local notation "P" => (ℝ×Y)

def phaseLineTime (s : ℝ) : Measure ℝ := volume.restrict (Ioc 0 s)

def phaseProductDensity (ρ : Measure P) (η : ℝ → ℝ) (χ : Y → ℝ) (x : P) : ℝ :=
  ∫ p, η (x.1-p.1)*χ (x.2-p.2) ∂ρ

def phaseProductMomentum (ρ : Measure P) (V : P → Y) (η : ℝ → ℝ) (χ : Y → ℝ) (x : P) : Y :=
  ∫ p, (η (x.1-p.1)*χ (x.2-p.2)) • V p ∂ρ

def phaseBalancedDensity (ρ : Measure P) (η : ℝ → ℝ) (χ c : Y → ℝ) (δ : ℝ) (x : P) : ℝ :=
  (1-δ)*phaseProductDensity ρ η χ x+δ*c x.2

def phaseBalancedMomentum (ρ : Measure P) (V : P → Y) (η : ℝ → ℝ) (χ : Y → ℝ)
    (δ : ℝ) (x : P) : Y := (1-δ) • phaseProductMomentum ρ V η χ x

def phaseBalancedVelocity (ρ : Measure P) (V : P → Y) (η : ℝ → ℝ) (χ c : Y → ℝ)
    (δ : ℝ) (x : P) : Y :=
  (phaseBalancedDensity ρ η χ c δ x)⁻¹ • phaseBalancedMomentum ρ V η χ δ x

theorem phase_product_density_eq_kernel_integral (s : ℝ) (l : Kernel ℝ Y) [IsMarkovKernel l]
    {η : ℝ → ℝ} (ηs : Continuous η) (ηc : HasCompactSupport η)
    {χ : Y → ℝ} (χs : Continuous χ) (χc : HasCompactSupport χ) (t : ℝ) (z : Y) :
    phaseProductDensity ((phaseLineTime s).compProd l) η χ (t,z) =
      ∫ u in Ioc 0 s, η (t-u)*(∫ y, χ (z-y) ∂l u) := by
  let R := phaseLineTime s
  let ρ := R.compProd l
  letI : IsFiniteMeasure R := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let G (p : P) := η (t-p.1)*χ (z-p.2)
  obtain ⟨C,hC⟩ := compact_fun_uniform_norm_bound ηs ηc
  obtain ⟨D,hD⟩ := compact_fun_uniform_norm_bound χs χc
  have iG : Integrable G ρ := by
    have m : Continuous G :=
      (ηs.comp (continuous_const.sub continuous_fst)).mul
        (χs.comp (continuous_const.sub continuous_snd))
    exact Integrable.of_bound m.aestronglyMeasurable (C*D) (ae_of_all _ fun p ↦ by
      change ‖η (t-p.1)*χ (z-p.2)‖ ≤ C*D
      rw [norm_mul]
      exact mul_le_mul (hC _) (hD _) (norm_nonneg _) ((norm_nonneg _).trans (hC 0)))
  change (∫ p, G p ∂ρ) = _
  rw [Measure.integral_compProd iG]
  apply integral_congr_ae
  refine ae_of_all _ fun u ↦ ?_
  change (∫ y, η (t-u)*χ (z-y) ∂l u) = _
  exact integral_const_mul _ _

theorem phase_product_momentum_line_component (ρ : Measure P) {V : P → Y}
    (iV : Integrable V ρ) {η : ℝ → ℝ} (ηs : Continuous η) (ηc : HasCompactSupport η)
    {χ : Y → ℝ} (χs : Continuous χ) (χc : HasCompactSupport χ) (t : ℝ) (z : Y) (j : Fin q) :
    phaseProductMomentum ρ V η χ (t,z) j =
      ∫ p, χ (z-p.2)*(η (t-p.1) • V p) j ∂ρ := by
  obtain ⟨C,hC⟩ := compact_fun_uniform_norm_bound ηs ηc
  obtain ⟨D,hD⟩ := compact_fun_uniform_norm_bound χs χc
  let w (p : P) := η (t-p.1)*χ (z-p.2)
  have cw : Continuous w :=
    (ηs.comp (continuous_const.sub continuous_fst)).mul
      (χs.comp (continuous_const.sub continuous_snd))
  have iw : Integrable (fun p ↦ w p • V p) ρ := by
    refine (iV.norm.const_mul (C*D)).mono' (cw.aestronglyMeasurable.smul iV.aestronglyMeasurable)
      (ae_of_all _ fun p ↦ ?_)
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    change ‖η (t-p.1)*χ (z-p.2)‖ ≤ C*D
    rw [norm_mul]
    exact mul_le_mul (hC _) (hD _) (norm_nonneg _) ((norm_nonneg _).trans (hC 0))
  let L : Y →L[ℝ] ℝ := ContinuousLinearMap.proj j
  change L (∫ p, w p • V p ∂ρ) = _
  rw [← ContinuousLinearMap.integral_comp_comm L iw]
  apply integral_congr_ae
  exact ae_of_all _ fun p ↦ by
    change (η (t-p.1)*χ (z-p.2)) * V p j = χ (z-p.2)*(η (t-p.1)*V p j)
    ring

theorem phase_balanced_derivative_of_kernel_divergence
    {s t : ℝ} (l : Kernel ℝ Y) [IsMarkovKernel l]
    (V : P → Y) (iV : Integrable V ((phaseLineTime s).compProd l))
    {η : ℝ → ℝ} (ηs : ContDiff ℝ ∞ η) (ηc : HasCompactSupport η)
    {χ : Y → ℝ} (χs : ContDiff ℝ ∞ χ) (χc : HasCompactSupport χ)
    (c : Y → ℝ) (δ : ℝ) (z : Y)
    (D : HasDerivAt (fun r ↦ ∫ u in Ioc 0 s, η (r-u)*(∫ y, χ (z-y) ∂l u))
      (-(∑ j : Fin q, deriv (fun τ : ℝ ↦
        ∫ p, χ (z+τ • (Pi.single j 1 : Y)-p.2)*(η (t-p.1) • V p) j
          ∂((phaseLineTime s).compProd l)) 0)) t) :
    let ρ := (phaseLineTime s).compProd l
    HasDerivAt (fun u ↦ phaseBalancedDensity ρ η χ c δ (u,z))
      (-(∑ j : Fin q, deriv (fun h : ℝ ↦
        phaseBalancedMomentum ρ V η χ δ (t,z+h • (Pi.single j 1 : Y)) j) 0)) t := by
  intro ρ
  have eq : (fun u ↦ phaseProductDensity ρ η χ (u,z)) =
      (fun r ↦ ∫ u in Ioc 0 s, η (r-u)*(∫ y, χ (z-y) ∂l u)) :=
    funext fun u ↦ phase_product_density_eq_kernel_integral s l ηs.continuous ηc χs.continuous χc u z
  let J := phaseProductMomentum ρ V η χ
  have hJ : ContDiff ℝ ∞ J := phase_product_regularizer_contDiff ρ iV ηs ηc χs χc
  have hp (j : Fin q) : DifferentiableAt ℝ
      (fun h : ℝ ↦ J (t,z+h • (Pi.single j 1 : Y)) j) 0 := by
    have ev : ContDiff ℝ 1 (fun y : Y ↦ y j) := contDiff_apply ℝ ℝ j
    exact (ev.differentiable_one _).comp _
      ((hJ.differentiable (by simp) _).comp _ (by fun_prop))
  have D' := (D.const_mul (1-δ)).add_const (δ*c z)
  have e (j : Fin q) :
      deriv (fun h : ℝ ↦ phaseBalancedMomentum ρ V η χ δ (t,z+h • (Pi.single j 1 : Y)) j) 0 =
      (1-δ)*deriv (fun h : ℝ ↦ J (t,z+h • (Pi.single j 1 : Y)) j) 0 := by
    change deriv (fun h : ℝ ↦ (1-δ)*J (t,z+h • (Pi.single j 1 : Y)) j) 0 = _
    exact ((hp j).hasDerivAt.const_mul (1-δ)).deriv
  have f (j : Fin q) : (fun h : ℝ ↦ J (t,z+h • (Pi.single j 1 : Y)) j) =
      (fun h : ℝ ↦ ∫ p, χ (z+h • (Pi.single j 1 : Y)-p.2)*(η (t-p.1) • V p) j ∂ρ) := by
    funext h
    exact phase_product_momentum_line_component ρ iV ηs.continuous ηc χs.continuous χc t _ j
  change HasDerivAt (fun u ↦ (1-δ)*phaseProductDensity ρ η χ (u,z)+δ*c z) _ t
  have eq' : (fun u ↦ (1-δ)*phaseProductDensity ρ η χ (u,z)+δ*c z) =
      (fun r ↦ (1-δ)*(∫ u in Ioc 0 s, η (r-u)*(∫ y, χ (z-y) ∂l u))+δ*c z) :=
    funext fun u ↦ by rw [congrFun eq u]
  rw [eq']
  apply D'.congr_deriv
  simp_rw [e,f,← Finset.mul_sum,mul_neg]
  rfl

#print axioms phase_product_density_eq_kernel_integral
#print axioms phase_product_momentum_line_component
#print axioms phase_balanced_derivative_of_kernel_divergence
end
end WassersteinHarmonicMapUniqueness
