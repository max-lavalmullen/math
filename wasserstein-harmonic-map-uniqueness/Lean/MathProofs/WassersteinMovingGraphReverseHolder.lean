import MathProofs.WassersteinMovingGraphTestMeasure
import MathProofs.WassersteinWideCapTestTransfer
import MathProofs.WassersteinRellichCapScale

/-! Transfer a projected cutoff estimate to the desired local closed-cap
    surface density; only the limiting graph projection is compared to surface
    measure. This avoids any claim about convergence of area Jacobians. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {Y Z : Type*} [MeasurableSpace Y] [MetricSpace Y] [BorelSpace Y] [MeasurableSpace Z]

set_option maxHeartbeats 1250000 in
theorem closed_cap_density_of_moving_projected_tests
    {μ ν σ : Measure Y} [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    (νj : ℕ → Measure Y) (β : Measure Z) [IsFiniteMeasure β]
    {F : Z → Y} {Fj : ℕ → Z → Y} (Fm : Measurable F) (Fjm : ∀ j, Measurable (Fj j))
    (hF : ∀ᵐ x ∂β, Tendsto (fun j ↦ Fj j x) atTop (𝓝 (F x)))
    {D U : Set Y} (DU : D ⊆ U) [(ν + σ.restrict U).WeaklyRegular]
    (eq : ∀ J, MeasurableSet J → J ⊆ D → μ.real J = ν.real J)
    {K : ℝ≥0} (K0 : 0 < K) (hσ : K • (β.map F) ≤ σ.restrict U)
    {A : ℝ} (A0 : 0 ≤ A)
    (hν : ∀ f : BoundedContinuousFunction Y ℝ,
      Tendsto (fun j ↦ ∫ x,f x ∂νj j) atTop (𝓝 (∫ x,f x ∂ν)))
    (bd : ∀ f : BoundedContinuousFunction Y ℝ, ∀ᶠ j in atTop,
      (∫ x,f x ∂νj j) ≤ A * Real.sqrt (∫ x,(f x)^2 ∂β.map (Fj j))) :
    ∃ (k : Y → ℝ) (hk : MemLp k 2 (σ.restrict D)),
      ‖hk.toLp k‖ ≤ A / Real.sqrt K ∧
      ∀ J, MeasurableSet J → J ⊆ D → μ.real J = ∫ x in J, k x ∂σ := by
  have k0 : 0 < (K:ℝ) := K0
  apply local_L2_density_of_wide_cap_continuous_test DU eq (div_nonneg A0 (Real.sqrt_nonneg _))
  intro f
  have hsq := moving_graph_integral_square_tendsto Fm Fjm hF f
  have H := le_of_tendsto_of_tendsto (hν f) (tendsto_const_nhds.mul
    (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)) (bd f)
  have BI : Integrable (fun y => (f y)^2) (σ.restrict U) :=
    Integrable.of_bound (f.continuous.pow 2).aestronglyMeasurable (‖f‖^2)
      (ae_of_all _ fun y => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm _) _)
  have hscale : (K:ℝ)*(∫ y, (f y)^2 ∂β.map F) ≤ ∫ y in U, (f y)^2 ∂σ := by
    have h := integral_mono_measure hσ (ae_of_all _ fun _ => sq_nonneg _) BI
    simpa only [integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul] using h
  have hh := Real.sqrt_le_sqrt hscale
  rw [Real.sqrt_mul k0.le] at hh
  have hh' : Real.sqrt (∫ y, (f y)^2 ∂β.map F) ≤
      Real.sqrt (∫ y in U, (f y)^2 ∂σ) / Real.sqrt K :=
    (le_div_iff₀ (Real.sqrt_pos_of_pos k0)).2 (by rwa [mul_comm])
  exact H.trans ((mul_le_mul_of_nonneg_left hh' A0).trans_eq (by ring))

theorem normalized_projected_scale_bound (n : ℕ) {r A S M w B σ : ℝ}
    (r0 : 0 < r) (A0 : 0 ≤ A) (S0 : 0 ≤ S) (M0 : 0 ≤ M) (w0 : 0 ≤ w)
    (B0 : 0 ≤ B) (σ0 : 0 ≤ σ)
    (hB : B^2 ≤ A*((M*r^(2-(n:ℝ))*w)^2 * ((r⁻¹)^3*r^n)))
    (hσ : σ ≤ S*r^((n:ℝ)-1)) :
    B*Real.sqrt σ ≤ (Real.sqrt (A*S)*M)*w := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,Real.sq_sqrt σ0,mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg A0 S0)]
  have R0 : 0 ≤ (M*r^(2-(n:ℝ))*w)^2 * ((r⁻¹)^3*r^n) := by positivity
  calc
    _ ≤ (A*((M*r^(2-(n:ℝ))*w)^2 * ((r⁻¹)^3*r^n)))*(S*r^((n:ℝ)-1)) :=
      mul_le_mul hB hσ σ0 (mul_nonneg A0 R0)
    _ = (A*S)*((M*r^(2-(n:ℝ))*w)^2 * ((r⁻¹)^3*r^n) * r^((n:ℝ)-1)) := by ring
    _ = _ := by rw [normalized_rellich_cap_scale n r0]; ring

#print axioms closed_cap_density_of_moving_projected_tests
#print axioms normalized_projected_scale_bound
end
end WassersteinHarmonicMapUniqueness
