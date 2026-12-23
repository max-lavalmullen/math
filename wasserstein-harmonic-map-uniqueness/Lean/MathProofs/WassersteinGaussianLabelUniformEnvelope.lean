import MathProofs.WassersteinGaussianSourceTail

/-! Uniform Gaussian envelopes for the source density and its constant
heat-time weak derivative, retaining only the original fiber L¹ norm. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff ENNReal NNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussianSource_constant_envelopes {d q : ℕ} {s R : ℝ} (hs : 0 < s) (hR : 0 ≤ R) :
    ∃ P : Coord q → ℝ, Integrable P volume ∧ (∀ z, 0 ≤ P z) ∧
      ∀ {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ]
        (v : Fin d → Phase d q → Coord q) (i : Fin d) (x : Coord d),
        (∀ᵐ y ∂κ x, heatNormSq y ≤ R) →
        (∀ j : Fin q, Integrable (fun y ↦ v i (x,y) j) (κ x)) →
        ∀ z, 0 ≤ gaussianSourceDensity (fun _ ↦ s) κ x z ∧
          gaussianSourceDensity (fun _ ↦ s) κ x z ≤ P z ∧
          |gaussianSourceDensityDeriv (fun _ ↦ s) κ v i x z| ≤
            P z*(∫ y, 1+∑ j,|v i (x,y) j| ∂κ x) := by
  let b := (2+R)/(2*s)
  let c := 1/(8*s)
  let C := heatNormalizingConstant q s*Real.exp (R/(4*s))
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 ≤ C := by dsimp [C,heatNormalizingConstant]; positivity
  let P (z : Coord q) := ((1+b)*C)*((1+heatNormSq z)^1*Real.exp (-c*heatNormSq z))
  have posS (z : Coord q) : 0 ≤ heatNormSq z := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨P,(gaussian_polynomial_integrable hc 1).const_mul _,fun z ↦ by have hz := posS z; dsimp [P]; positivity,?_⟩
  intro κ _ v i x hY iV z
  let T (y : Coord q) := 1+∑ j,|v i (x,y) j|
  let ss := Real.toNNReal s
  have hss : (ss:ℝ) = s := Real.coe_toNNReal _ hs.le
  have G (y : Coord q) : 0 ≤ gaussianRealHeatKernel s y z := by
    unfold gaussianRealHeatKernel heatNormalizingConstant
    positivity
  have Gab (y : Coord q) (hh : heatNormSq y ≤ R) :
      gaussianRealHeatKernel s y z ≤ C*Real.exp (-c*heatNormSq z) := by
    have h := (gaussian_heat_uniform_tail_pointwise (b:=s) hs
      (show s ≤ (ss:ℝ) by rw [hss]) (show (ss:ℝ) ≤ s by rw [hss]) y z hh).2
    have E : -(heatNormSq z/2-R)/(4*s) = R/(4*s)+(-c*heatNormSq z) := by dsimp [c]; ring
    rw [E,Real.exp_add,← mul_assoc] at h
    rwa [← gaussianRealHeatKernel_agrees,hss] at h
  have I : Integrable (fun y ↦ gaussianRealHeatKernel s y z) (κ x) := by
    apply (integrable_const (C*Real.exp (-c*heatNormSq z))).mono'
      ((gaussian_real_heat_measurable_on_phase (d:=d) (τ:=fun _ ↦ s) measurable_const z).comp
        ((measurable_const (a:=x)).prodMk measurable_id)).aestronglyMeasurable
    exact hY.mono fun y hy ↦ by
      change |gaussianRealHeatKernel s y z| ≤ _
      rw [abs_of_nonneg (G y)]
      exact Gab y hy
  have J : gaussianSourceDensity (fun _ ↦ s) κ x z ≤ C*Real.exp (-c*heatNormSq z) := by
    exact (integral_mono_ae I (integrable_const _) (hY.mono fun y hy ↦ Gab y hy)).trans_eq (by simp)
  refine ⟨integral_nonneg G,J.trans ?_,?_⟩
  · dsimp [P]
    rw [pow_one]
    have h1 : 1 ≤ (1+b)*(1+heatNormSq z) := by nlinarith [posS z,mul_nonneg hb (posS z)]
    calc
      _ ≤ ((1+b)*(1+heatNormSq z))*(C*Real.exp (-c*heatNormSq z)) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ C*Real.exp (-c*heatNormSq z))
      _ = _ := by ring

  · have TI : Integrable T (κ x) :=
      (integrable_const 1).add (integrable_finset_sum Finset.univ fun j _ ↦ (iV j).abs)
    unfold gaussianSourceDensityDeriv
    simp only [fderiv_const_apply,ContinuousLinearMap.zero_apply,zero_mul,zero_add]
    rw [← integral_const_mul]
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (TI.const_mul (P z))
    filter_upwards [hY] with y hy
    have F := gaussian_source_coefficient_polynomial (a:=s) (t:=s) (T:=0) (c:=0) hs le_rfl hR le_rfl
      (by simp) y z (v i (x,y)) hy
    simp only [zero_mul,zero_add] at F
    change |gaussianRealHeatKernel s y z*gaussianKernelLatentFactor s y z (v i (x,y))| ≤
      P z*T y
    rw [abs_mul,abs_of_nonneg (G y)]
    have Y0 : 0 ≤ ∑ j,|v i (x,y) j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have V : b*(∑ j,|v i (x,y) j|) ≤ (1+b)*T y := by dsimp [T]; nlinarith [mul_nonneg hb Y0]
    refine (mul_le_mul (Gab y hy) F (abs_nonneg _) (by positivity)).trans ?_
    calc
      _ = (C*Real.exp (-c*heatNormSq z)*(1+heatNormSq z))*(b*(∑ j,|v i (x,y) j|)) := by ring
      _ ≤ (C*Real.exp (-c*heatNormSq z)*(1+heatNormSq z))*((1+b)*T y) :=
        mul_le_mul_of_nonneg_left V (mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (by linarith [posS z]))
      _ = P z*T y := by dsimp [P]; rw [pow_one]; ring

#print axioms gaussianSource_constant_envelopes
end
end WassersteinHarmonicMapUniqueness
