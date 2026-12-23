import MathProofs.WassersteinDualMetricIntegral
import MathProofs.WassersteinFiniteDualRecovery

/-! Lower-limit assembly: a vanishing Taylor error, the limit of
the dual pairing, and the finite-test recovery imply a kinetic bound. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ} {K : Set (Coord q)}
local notation "X" => SourceEuclidean d

theorem moving_metricDualPair_integral_tendsto {Ω : Set X} (hΩ : IsOpen Ω)
    (F : X → X → ℝ) (mF : Measurable (fun p : X×X ↦ F p.1 p.2))
    (iF : Integrable (fun p : X×X ↦ F p.1 p.2) (dualPairMeasure (d:=d) Ω)) :
    Tendsto (fun t ↦ ∫ p, metricDualPair Ω t F p ∂dualPairMeasure Ω) (𝓝[>] 0)
      (𝓝 (∫ p : X×X, F p.1 p.2 ∂dualPairMeasure Ω)) := by
  have aeX : ∀ᵐ p : X×X ∂dualPairMeasure Ω, p.1 ∈ Ω := by
    exact (ae_prod_iff_ae_ae (p:=fun p : X×X ↦ p.1 ∈ Ω) (hΩ.measurableSet.preimage measurable_fst)).2
      ((ae_restrict_mem hΩ.measurableSet).mono (fun _ h ↦ ae_of_all _ (fun _ ↦ h)))
  apply tendsto_integral_filter_of_dominated_convergence (fun p : X×X ↦ ‖F p.1 p.2‖)
  · filter_upwards with t
    have mS := ((measurable_fst.add (measurable_snd.const_smul t)) hΩ.measurableSet)
    have eq : metricDualPair Ω t F =
        {p : X×X | p.1+t • p.2 ∈ Ω}.indicator (fun p ↦ F p.1 p.2) := by
      funext p; by_cases h : p.1+t • p.2 ∈ Ω <;> simp [metricDualPair,h]
    rw [eq]
    exact (mF.indicator mS).aestronglyMeasurable
  · filter_upwards with t
    exact ae_of_all _ (fun p ↦ by
      by_cases h : p.1+t • p.2 ∈ Ω <;> simp [metricDualPair,h,norm_nonneg])
  · exact iF.norm
  · filter_upwards [aeX] with p hp
    apply tendsto_const_nhds.congr'
    have T : Tendsto (fun t : ℝ ↦ p.1+t • p.2) (𝓝[>] 0) (𝓝 p.1) := by
      have C : Continuous (fun t : ℝ ↦ p.1+t • p.2) := by fun_prop
      simpa only [zero_smul,add_zero] using (C.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [T.eventually (hΩ.mem_nhds hp)] with t ht
    unfold metricDualPair
    symm
    apply indicator_of_mem
    exact ht

theorem kinetic_lower_of_test_bounds
    {Ω : Set (Coord d)} {μ : Kernel (Coord d) (Coord q)}
    [IsFiniteMeasure (phaseMeasure Ω μ)] {T : Type*} {l : Filter T} [l.NeBot]
    {ε E : ℝ} (e0 : 0 ≤ E) {h energy : T → ℝ}
    (hε : Tendsto h l (𝓝 ε)) (eps0 : ε = 0) (hE : Tendsto energy l (𝓝 E))
    (J : (WeakTest Ω q →₀ ℝ) → T → ℝ) (C : (WeakTest Ω q →₀ ℝ) → ℝ)
    (lim : ∀ c, Tendsto (J c) l
      (𝓝 (dualRhs (weakFieldRhs (phaseMeasure Ω μ)) c -
        ‖dualCombo (weakRieszTest (phaseMeasure Ω μ)) c‖^2/2)))
    (bd : ∀ c, ∀ᶠ t in l, J c t ≤ (1+2*h t*C c)*energy t) :
    dirichletEnergy Ω μ ≤ ENNReal.ofReal E := by
  apply dirichletEnergy_le_finite_weak_dual E e0
  intro c
  have B := ((tendsto_const_nhds (x:=(1:ℝ))).add (((tendsto_const_nhds (x:=(2:ℝ))).mul hε).mul (tendsto_const_nhds (x:=C c)))).mul hE
  have R : Tendsto (fun t ↦ (1+2*h t*C c)*energy t) l (𝓝 E) := by
    simpa only [eps0,mul_zero,zero_mul,add_zero,one_mul] using B
  exact le_of_tendsto_of_tendsto (lim c) R (bd c)

#print axioms moving_metricDualPair_integral_tendsto
#print axioms kinetic_lower_of_test_bounds
end
end WassersteinHarmonicMapUniqueness
