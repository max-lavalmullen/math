import MathProofs.WassersteinPrescribedLineFloor
import MathProofs.WassersteinBalancedLineLaws

/-! For a good line select one stationary floor for all interior times.
The actual smoothed laws are probability measures with a weak test derivative. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Function
open scoped ENNReal ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1800000
variable {q : ℕ}
local notation "Y" => Coord q
local notation "P" => (ℝ×Y)

theorem balanced_line_prescribed_weak_equation
    {s ε : ℝ} (l : Kernel ℝ Y) [IsMarkovKernel l] (V : P → Y)
    (iV : Integrable V ((phaseLineTime s).compProd l))
    {K : Set Y} (cK : IsCompact K)
    (support : ∀ᵐ p ∂((phaseLineTime s).compProd l), p.2 ∈ K)
    {η : ℝ → ℝ} (ηs : ContDiff ℝ ∞ η) (ηc : HasCompactSupport η)
    (η0 : ∀ u, 0 ≤ η u) (nη : (∫ u, η u ∂volume) = 1)
    (sη : ∀ u ∉ Icc (-ε) ε, η u = 0)
    {χ : Y → ℝ} (χs : ContDiff ℝ ∞ χ) (χc : HasCompactSupport χ)
    (χ0 : ∀ z, 0 ≤ χ z) (nχ : (∫ z, χ z ∂volume) = 1)
    {S : Set Y} (cS : IsCompact S) (hS : ∀ y ∈ K, ∀ w ∈ tsupport χ, y+w ∈ S)
    {c : Y → ℝ} (cs : ContDiff ℝ ∞ c) (ci : Integrable c volume)
    (cn : (∫ z, c z ∂volume) = 1) (cp : ∀ z, 0 ≤ c z)
    (cpos : ∀ z ∈ S, 0 < c z)
    {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1)
    (moment : ∀ f : Y → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → ψ 0 = 0 → ψ s = 0 →
      (∫ t in Ioc 0 s, (∫ y, f y ∂l t)*deriv ψ t) =
        -(∫ t in Ioc 0 s, (∫ y, fderiv ℝ f y (V (t,y)) ∂l t)*ψ t)) :
    let ρ := (phaseLineTime s).compProd l
      let r := phaseBalancedDensity ρ η χ c δ
      let b := phaseBalancedVelocity ρ V η χ c δ
      ContDiff ℝ ∞ r ∧ ContDiff ℝ ∞ b ∧ tsupport b ⊆ univ ×ˢ S ∧
      ∀ t, ε < t → t+ε < s →
        IsProbabilityMeasure (volume.withDensity (fun z ↦ ENNReal.ofReal (r (t,z)))) ∧
        ∀ f : Y → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
          HasDerivAt (fun u ↦ ∫ z, f z*r (u,z) ∂volume)
            (∫ z, r (t,z)*fderiv ℝ f z (b (t,z)) ∂volume) t := by
  intro ρ
  let R := phaseLineTime s
  letI : IsFiniteMeasure R := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  letI : IsFiniteMeasure ρ := inferInstanceAs (IsFiniteMeasure (R.compProd l))
  obtain ⟨rs,bs,sb,rj⟩ :=
    phase_product_regularizer_prescribed_drift ρ iV cK support ηs ηc η0 χs χc χ0
      cS hS cs cpos δ0 δ1
  let r := phaseBalancedDensity ρ η χ c δ
  let j := phaseBalancedMomentum ρ V η χ δ
  let b := phaseBalancedVelocity ρ V η χ c δ
  have js : ContDiff ℝ ∞ j :=
    (phase_product_regularizer_contDiff ρ iV ηs ηc χs χc).const_smul _
  refine ⟨rs,bs,sb,?_⟩
  intro t ht hu
  refine ⟨phase_balanced_law_mass l ηs.continuous ηc η0 nη sη ht hu.le
    χs.continuous χc χ0 nχ ci cp cn δ0.le δ1,?_⟩
  intro f fs fc
  apply regularized_drift_weak_test_derivative (r:=r) (j:=j) (b:=b)
    (rs.of_le (by simp)) (js.of_le (by simp)) t rj ?_ fs fc
  intro z
  have hη0 : η t = 0 := sη t (fun h ↦ (not_le_of_gt ht) h.2)
  have hη1 : η (t-s) = 0 := sη (t-s) (fun h ↦ by linarith [h.1])
  have w := moment (fun y ↦ χ (z-y)) (χs.comp (contDiff_const.sub contDiff_id))
    (χc.comp_homeomorph (Homeomorph.subLeft z))
  have D := smoothed_line_density_has_flux_divergence s l V iV
    (χs.of_le (by simp)) χc (ηs.of_le (by simp)) ηc z t hη0 hη1 w
  exact phase_balanced_derivative_of_kernel_divergence l V iV ηs ηc χs χc c δ z D

#print axioms balanced_line_prescribed_weak_equation
end
end WassersteinHarmonicMapUniqueness
