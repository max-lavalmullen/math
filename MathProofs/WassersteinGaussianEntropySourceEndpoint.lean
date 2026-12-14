import MathProofs.WassersteinGaussianEntropyPositive
import MathProofs.WassersteinEntropyZeroCutoff
import MathProofs.WassersteinSmoothCutoffControl

/-! Control the actual source entropy through the squared cutoff's
zero set, in L¹ with the cutoff weights required by integration by parts. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussianSourceEntropy_measurable {d q : ℕ}
    (κ : Kernel (Coord d) (Coord q)) [IsMarkovKernel κ]
    {τ : Coord d → ℝ} (hτ : ContDiff ℝ ∞ τ) (i : Fin d) :
    Measurable (gaussianSourceEntropy τ κ) := by
  have Q := (gaussianSourceDensity_and_deriv_measurable κ τ hτ
    (fun _ _ ↦ (0 : Coord q)) i measurable_const).1
  exact ((Q.mul Q.log).stronglyMeasurable.integral_prod_right').measurable

theorem gaussianSourceEntropy_weighted_integrable {d q : ℕ} {Ω : Set (Coord d)}
    (hΩ : MeasurableSet Ω) {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ]
    {D : Set (Coord q)} (hD : MeasurableSet D)
    (hκ : ∀ᵐ x ∂volume.restrict Ω, κ x Dᶜ = 0)
    {R : ℝ} (hR : 0 ≤ R) (hDsq : ∀ y ∈ D, heatNormSq y ≤ R)
    {f : Coord d → ℝ} (hf : ContDiff ℝ ∞ f) (hC : HasCompactSupport f)
    (hFΩ : tsupport f ⊆ Ω) (hF : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (i : Fin d) :
    let τ (x : Coord d) := ε*(f x)^2
    let B := gaussianSourceEntropy τ κ
    let C := |Real.log (heatNormalizingConstant q 1)|+R/2+(q:ℝ) +
      (q:ℝ)/2*(|Real.log ε|+2)
    Integrable (fun x ↦ f x*|B x|) volume ∧
      (∫ x, f x*|B x|) ≤ C*(volume : Measure (Coord d)).real (tsupport f) := by
  intro τ B C
  have hτ : ContDiff ℝ ∞ τ := contDiff_const.mul (hf.pow 2)
  have mB : Measurable B := gaussianSourceEntropy_measurable κ hτ i
  have c0 : 0 ≤ C := by dsimp [C]; positivity
  have Hκ := (ae_restrict_iff' hΩ).mp hκ
  let F := (tsupport f).indicator (fun _ ↦ C)
  have IF : Integrable F volume := (integrable_indicator_iff (isClosed_tsupport _).measurableSet).mpr
    (integrableOn_const hC.isCompact.measure_lt_top.ne)
  have H : ∀ᵐ x ∂volume, f x*|B x| ≤ F x := by
    filter_upwards [Hκ] with x hx
    by_cases hfx : f x = 0
    · rw [hfx,zero_mul]
      exact indicator_nonneg (fun _ _ ↦ c0) _
    · have hfp : 0 < f x := lt_of_le_of_ne (hF x).1 (Ne.symm hfx)
      have hSup : x ∈ tsupport f := subset_closure hfx
      have hu : ∀ᵐ y ∂κ x, heatNormSq y ≤ R :=
        (ae_iff.mpr (hx (hFΩ hSup))).mono hDsq
      have J := gaussian_entropy_cutoff_weight (κ x) hR hu hε hε1 hfp (hF x).2
      dsimp only at J
      have htx : 0 ≤ τ x := by dsimp [τ]; positivity
      have E : B x = ∫ z, (∫ y, gaussianHeatDensity (Real.toNNReal (ε*(f x)^2)) (y,z) ∂κ x) *
          Real.log (∫ y, gaussianHeatDensity (Real.toNNReal (ε*(f x)^2)) (y,z) ∂κ x) := by
        unfold B gaussianSourceEntropy
        apply integral_congr_ae
        exact Eventually.of_forall fun z ↦ congrArg (fun r : ℝ ↦ r*Real.log r)
          (gaussianSourceDensity_agrees (κ:=κ) x z htx)
      rw [← E] at J
      rw [show F x = C from indicator_of_mem hSup _]
      have c₁ : 0 ≤ |Real.log (heatNormalizingConstant q 1)|+R/2+(q:ℝ) := by positivity
      have c₂ : f x*|Real.log ε| ≤ |Real.log ε| :=
        mul_le_of_le_one_left (abs_nonneg _) (hF x).2
      have c₃ : 2*(1-f x) ≤ 2 := by linarith [(hF x).1]
      exact J.trans (add_le_add (mul_le_of_le_one_left c₁ (hF x).2)
        (mul_le_mul_of_nonneg_left (add_le_add c₂ c₃) (by positivity)))
  have I : Integrable (fun x ↦ f x*|B x|) volume := by
    apply IF.mono' (hf.continuous.measurable.mul mB.abs).aestronglyMeasurable
    filter_upwards [H] with x hx
    change ‖f x * |B x|‖ ≤ F x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hF x).1 (abs_nonneg _))]
    exact hx
  refine ⟨I,(integral_mono_ae I IF H).trans_eq ?_⟩
  rw [show F = (tsupport f).indicator (fun _ ↦ C) from rfl,
    integral_indicator (isClosed_tsupport _).measurableSet,setIntegral_const,smul_eq_mul,mul_comm]

#print axioms gaussianSourceEntropy_weighted_integrable
end
end WassersteinHarmonicMapUniqueness
