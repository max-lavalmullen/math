import MathProofs.WassersteinPrescribedLineEquation
import MathProofs.WassersteinBalancedLineAction
import MathProofs.WassersteinBalancedLineMeasure
import MathProofs.WassersteinSmoothEndpointAction

/-! The sharp endpoint inequality for the balanced pair of interior line
laws uses the original projected energy on the expanded interval. -/
open MeasureTheory MeasureTheory.Measure Set Filter Function ProbabilityTheory
open scoped ENNReal ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 2100000
variable {q : ℕ}
local notation "Y" => Coord q
local notation "P" => (ℝ×Y)

theorem balanced_line_prescribed_endpoint_action
    {s ε : ℝ} (l : Kernel ℝ Y) [IsMarkovKernel l] {V : P → Y} (mV : Measurable V)
    (iV : Integrable V ((phaseLineTime s).compProd l))
    (iA : Integrable (fun p ↦ ‖dualEuclidean q (V p)‖^2) ((phaseLineTime s).compProd l))
    {K : Set Y} (cK : IsCompact K)
    (support : ∀ᵐ p ∂((phaseLineTime s).compProd l), p.2 ∈ K)
    {η : ℝ → ℝ} (ηs : ContDiff ℝ ∞ η) (ηc : HasCompactSupport η)
    (η0 : ∀ u, 0 ≤ η u) (nη : (∫ u, η u ∂volume) = 1)
    (sη : ∀ u ∉ Icc (-ε) ε, η u = 0)
    {χ : Y → ℝ} (χs : ContDiff ℝ ∞ χ) (χc : HasCompactSupport χ)
    (χ0 : ∀ z, 0 ≤ χ z) (nχ : (∫ z, χ z ∂volume) = 1)
    {S : Set Y} (cS : IsCompact S) (hS : ∀ y ∈ K, ∀ w ∈ tsupport χ, y+w ∈ S)
    {c : Y → ℝ} (cs : ContDiff ℝ ∞ c) (cc : HasCompactSupport c) (ci : Integrable c volume)
    (cn : (∫ z, c z ∂volume) = 1) (cp : ∀ z, 0 ≤ c z)
    (cpos : ∀ z ∈ S, 0 < c z)
    {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1)
    (moment : ∀ f : Y → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → ψ 0 = 0 → ψ s = 0 →
      (∫ t in Ioc 0 s, (∫ y, f y ∂l t)*deriv ψ t) =
        -(∫ t in Ioc 0 s, (∫ y, fderiv ℝ f y (V (t,y)) ∂l t)*ψ t)) :
    let ρ := (phaseLineTime s).compProd l
    (∀ t, (volume.withDensity (fun z ↦ ENNReal.ofReal
      (phaseBalancedDensity ρ η χ c δ (t,z)))) (S ∪ tsupport c)ᶜ = 0) ∧
      ∀ a b : ℝ, a ≤ b → ε < a → b+ε < s →
      let r := phaseBalancedDensity ρ η χ c δ
      let μ (u : ℝ) : Measure Y := volume.withDensity (fun z ↦ ENNReal.ofReal (r (u,z)))
      wassersteinSquared (μ a) (μ b) ≤ ENNReal.ofReal ((b-a)*
          ∫ t in Ioc (a-ε) (b+ε), (Ioc 0 s).indicator
            (fun t ↦ ∫ y, ‖dualEuclidean q (V (t,y))‖^2 ∂l t) t) := by
  intro ρ
  obtain ⟨rs,Us,Uc,weak⟩ :=
    balanced_line_prescribed_weak_equation l V iV cK support ηs ηc η0 nη sη
      χs χc χ0 nχ cS hS cs ci cn cp cpos δ0 δ1 moment
  let K' := S ∪ tsupport c
  have cK' : IsCompact K' := cS.union cc
  have off (t : ℝ) (z : Y) (hz : z ∉ K') : phaseBalancedDensity ρ η χ c δ (t,z) = 0 := by
    have c0 : c z = 0 := by
      by_contra h
      exact hz (Or.inr (subset_closure h))
    unfold phaseBalancedDensity phaseProductDensity
    rw [c0, mul_zero, add_zero]
    have e : (∫ p : P, η (t-p.1)*χ (z-p.2) ∂ρ) = ∫ _ : P, (0 : ℝ) ∂ρ := by
      apply integral_congr_ae
      filter_upwards [support] with p hp
      have zz : χ (z-p.2) = 0 := by
        by_contra h
        apply hz
        apply Or.inl
        convert hS p.2 hp (z-p.2) (subset_closure h) using 1
        abel
      simp [zz]
    simp [e]
  have sK' (t : ℝ) : (volume.withDensity (fun z ↦ ENNReal.ofReal
      (phaseBalancedDensity ρ η χ c δ (t,z)))) K'ᶜ = 0 := by
    rw [withDensity_apply _ cK'.measurableSet.compl,← lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem cK'.measurableSet.compl] with z hz
    simp [off t z hz]
  refine ⟨sK',?_⟩
  intro a b ab h₁ h₂ r μ
  let U := phaseBalancedVelocity ρ V η χ c δ
  have r0 (p : P) : 0 ≤ r p := phase_balanced_density_nonneg ρ η0 χ0 cp δ0.le δ1 p
  have p (t : ℝ) (ht : t ∈ Icc a b) : IsProbabilityMeasure (μ t) :=
    (weak t (h₁.trans_le ht.1) ((add_le_add_right ht.2 ε).trans_lt h₂)).1
  have W (g : Y → ℝ) (gs : ContDiff ℝ 1 g) (gc : HasCompactSupport g)
      (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun u ↦ ∫ z, g z*r (u,z) ∂volume)
        (∫ z, r (t,z)*fderiv ℝ g z (U (t,z)) ∂volume) t :=
    (weak t (h₁.trans_le ht.1) ((add_le_add_right ht.2 ε).trans_lt h₂)).2 g gs gc
  have us : ContDiff ℝ 2 U := Us.of_le (by
    change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top)
  obtain ⟨Q,cQ,u,v,eq1,eq2,upper⟩ :=
    smooth_density_confined_endpoint_action rs.continuous r0 us cS Uc ab cK'
      p (sK' a) (sK' b) W
  have i (t : ℝ) : (∫ z, ‖dualEuclidean q (U (t,z))‖^2 ∂μ t) =
      ∫ z, r (t,z)*‖dualEuclidean q (U (t,z))‖^2 ∂volume := by
    have m : Measurable (fun z ↦ ENNReal.ofReal (r (t,z))) :=
      (rs.continuous.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    rw [show μ t = _ from rfl,integral_withDensity_eq_integral_toReal_smul m
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (r0 _),smul_eq_mul]
  have action := phase_balanced_action_euclidean ab l mV iV iA ηs.continuous ηc η0 nη sη
    χs.continuous χc χ0 nχ δ0.le δ1 cs.continuous.measurable cp
  have eu : confinedLaw u = μ a := eq1
  have ev : confinedLaw v = μ b := eq2
  rw [← eu,← ev,confined_wassersteinSquared_eq_ofReal cQ]
  apply ENNReal.ofReal_le_ofReal
  apply upper.trans
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ab)
  change (∫ t in Ioc a b, ∫ z, ‖dualEuclidean q (U (t,z))‖^2 ∂μ t) ≤ _
  simp_rw [i]
  exact action

#print axioms balanced_line_prescribed_endpoint_action
end
end WassersteinHarmonicMapUniqueness
