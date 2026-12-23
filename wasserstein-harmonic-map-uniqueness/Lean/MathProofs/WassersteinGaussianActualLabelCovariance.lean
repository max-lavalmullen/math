import MathProofs.WassersteinGaussianActualLabel
import MathProofs.WassersteinGaussianLabelFluxError

/-! The manuscript's exact label commutator, using the half law rather
than an auxiliary label, obeys the one-quarter kinetic defect bound. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussianActualLabel_flux_commutator_bound {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ ν : Measure (HeatCoord q)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {v : HeatCoord q → ℝ} (mv : Measurable v) (iv : Integrable v μ)
    (ivM : MemLp v 2 (equalMixture μ ν)) :
    let k := gaussianHeatObservation (q:=q) s hs
    let M := equalMixture μ ν
    let l := mixtureLabel μ ν
    let ρ := observationDensity k M
    let h := observationPredictor k M l
    let c (z : HeatCoord q) := (1/2:ℝ)*observationFlux k μ v z - h z*observationFlux k M v z
    Integrable (fun z ↦ (c z)^2/ρ z) volume ∧
    (∫ z,(c z)^2/ρ z) ≤ (1/4:ℝ)*((∫ y,v y^2 ∂M)-
      (∫ z,(observationFlux k M v z)^2/ρ z)) := by
  intro k M l ρ h c
  let u (y : HeatCoord q) := max 0 (min 1 (l y))
  have mu : Measurable u := measurable_const.max (measurable_const.min (measurable_mixtureLabel _ _))
  have bu (y : HeatCoord q) : 0 ≤ u y ∧ u y ≤ 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have ae : u =ᵐ[M] l := (mixtureLabel_bounds μ ν).mono fun y hy ↦ by
    dsimp only [u]
    rw [min_eq_right hy.2,max_eq_right hy.1]
  have hEq (z : HeatCoord q) : observationPredictor k M u z = h z := by
    unfold h observationPredictor observationFlux
    rw [integral_congr_ae (ae.mono fun y hy ↦ congrArg (fun a ↦ k.dens (y,z)*a) hy)]
  have gEq (z : HeatCoord q) : observationFlux k M (fun y ↦ u y*v y) z =
      (1/2:ℝ)*observationFlux k μ v z := by
    rw [← gaussianActualLabel_flux hs μ ν mv iv z]
    unfold observationFlux
    exact integral_congr_ae (ae.mono fun y hy ↦ by
      change k.dens (y,z)*(u y*v y) = k.dens (y,z)*(l y*v y)
      rw [hy])
  have F (z : HeatCoord q) : c z = ρ z * gaussianLabelCovariance hs M u v z := by
    have G := gaussianLabelFlux_error_eq_density_mul_covariance hs M z mu bu mv ivM
    change observationFlux k M (fun y ↦ u y*v y) z -
      observationPredictor k M u z*observationFlux k M v z = _ at G
    rw [hEq,gEq] at G
    exact G
  have S (z : HeatCoord q) : (c z)^2/ρ z = ρ z*(gaussianLabelCovariance hs M u v z)^2 := by
    rw [F]
    have R : ρ z ≠ 0 := (gaussianMass_positive hs M z).ne'
    field_simp [R]
    ring
  simpa only [S] using gaussianLabelCovariance_kinetic_defect hs M mu bu mv ivM

#print axioms gaussianActualLabel_flux_commutator_bound
end
end WassersteinHarmonicMapUniqueness
