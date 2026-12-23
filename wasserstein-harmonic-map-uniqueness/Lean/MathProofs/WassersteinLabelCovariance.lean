import MathProofs.WassersteinObservationKinetic

/-! The sharp 1/4 conditional covariance bound for labels in [0,1].
This is stated for an actual probability law, ready for the posterior
law in the two renormalization identities. -/
open MeasureTheory Set Filter
open scoped ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem integral_cauchy_schwarz_sq_real {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x,f x*g x ∂μ)^2 ≤ (∫ x,(f x)^2 ∂μ)*(∫ x,(g x)^2 ∂μ) := by
  let F := hf.toLp f
  let G := hg.toLp g
  have eF : F =ᵐ[μ] f := hf.coeFn_toLp
  have eG : G =ᵐ[μ] g := hg.coeFn_toLp
  have c := real_inner_mul_inner_self_le F G
  rw [real_inner_self_eq_norm_sq F,real_inner_self_eq_norm_sq G,
    l2_norm_sq_eq_integral_general μ F,l2_norm_sq_eq_integral_general μ G,L2.inner_def] at c
  have I : (fun x ↦ inner ℝ (F x) (G x)) =ᵐ[μ] fun x ↦ f x*g x := by
    filter_upwards [eF,eG] with x fx gx
    change F x = f x at fx
    change G x = g x at gx
    rw [fx,gx]
    change g x * f x = f x * g x
    exact mul_comm _ _
  rw [integral_congr_ae I,integral_congr_ae (eF.mono (fun _ e ↦ congrArg (fun r : ℝ ↦ r^2) e)),
    integral_congr_ae (eG.mono (fun _ e ↦ congrArg (fun r : ℝ ↦ r^2) e)),← pow_two] at c
  exact c

theorem probability_unit_label_variance_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {h : X → ℝ}
    (mh : AEStronglyMeasurable h μ) (hb : ∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ 1) :
    (∫ x, (h x-(∫ y,h y ∂μ))^2 ∂μ) ≤ 1/4 := by
  let c := ∫ y,h y ∂μ
  have I₁ : Integrable h μ := (integrable_const (1:ℝ)).mono' mh (by
    filter_upwards [hb] with x hx
    simpa only [Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2)
  have I₂ : Integrable (fun x ↦ (h x)^2) μ :=
    I₁.mono' (mh.aemeasurable.pow_const 2).aestronglyMeasurable (by
      filter_upwards [hb] with x hx
      change |(h x)^2| ≤ h x
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [mul_le_mul_of_nonneg_left hx.2 hx.1])
  have h2 : (∫ x,(h x)^2 ∂μ) ≤ c := integral_mono_ae I₂ I₁
    (hb.mono fun _ hx ↦ by nlinarith [mul_le_mul_of_nonneg_left hx.2 hx.1])
  have E : (∫ x,(h x-c)^2 ∂μ)=(∫ x,(h x)^2 ∂μ)-c^2 := by
    calc
      _ = ∫ x,(h x)^2-(2*c)*h x+c^2 ∂μ :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
      _ = (∫ x,(h x)^2-(2*c)*h x ∂μ)+(∫ _ : X,c^2 ∂μ) :=
        integral_add (I₂.sub (I₁.const_mul (2*c))) (integrable_const _)
      _ = _ := by
        have H : (∫ x,(h x)^2-(2*c)*h x ∂μ) =
            (∫ x,(h x)^2 ∂μ)-(∫ x,(2*c)*h x ∂μ) := integral_sub I₂ (I₁.const_mul (2*c))
        rw [H,integral_const_mul,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
        change (∫ x,h x^2 ∂μ)-2*c*c+c^2 = _
        ring
  change (∫ x, (h x-c)^2 ∂μ) ≤ _
  rw [E]
  nlinarith [sq_nonneg (c-(1/2:ℝ))]

theorem probability_unit_label_covariance_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {h v : X → ℝ}
    (mh : AEStronglyMeasurable h μ) (hb : ∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ 1)
    (hv : MemLp v 2 μ) (c : ℝ) :
    (∫ x, (h x-(∫ y,h y ∂μ))*(v x-c) ∂μ)^2 ≤
      (1/4:ℝ)*(∫ x, (v x-c)^2 ∂μ) := by
  have H : MemLp h 2 μ := MemLp.of_bound mh 1 (by
    filter_upwards [hb] with x hx
    simpa only [Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2)
  have P := integral_cauchy_schwarz_sq_real (H.sub (memLp_const (∫ y,h y ∂μ)))
    (hv.sub (memLp_const c))
  exact P.trans (mul_le_mul_of_nonneg_right (probability_unit_label_variance_le mh hb)
    (integral_nonneg fun _ ↦ sq_nonneg _))

#print axioms probability_unit_label_covariance_le
end
end WassersteinHarmonicMapUniqueness
