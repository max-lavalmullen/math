import MathProofs.WassersteinGaussianEntropySourceMixed
import MathProofs.WassersteinEntropyZeroBoundaryIBP

/-! The actual variable Gaussian entropy term has no missing source
boundary contribution and obeys O(ε (1+|log ε|)) through the zero set. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussianSourceEntropy_zeroBoundary_and_log_bound {d q : ℕ} {Ω : Set (Coord d)}
    (hΩ : IsOpen Ω) {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ]
    [IsFiniteMeasure (phaseMeasure Ω κ)]
    {v : Fin d → Phase d q → Coord q} (hv : AdmissibleVelocity Ω κ v)
    {D : Set (Coord q)} (hD : IsCompact D)
    (hκ : ∀ᵐ x ∂volume.restrict Ω, κ x Dᶜ = 0)
    {R : ℝ} (hR : 0 ≤ R) (hDsq : ∀ y ∈ D, heatNormSq y ≤ R)
    {f : Coord d → ℝ} (hf : ContDiff ℝ ∞ f) (hC : HasCompactSupport f)
    (hFΩ : tsupport f ⊆ Ω) (hF : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (i : Fin d) (mv : Measurable (v i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      let τ (x : Coord d) := ε*(f x)^2
      let B := gaussianSourceEntropy τ κ
      let Q := gaussianSourceEntropyFlux τ κ v i
      let e : Coord d := Pi.single i 1
      let a := sourceDirectional e τ
      let A := sourceDirectional e a;
      -(∫ x, a x*Q x) = (∫ x, A x*B x) ∧
        |(∫ x, A x*B x)| ≤ C*ε*(1+|Real.log ε|) := by
  let e : Coord d := Pi.single i 1
  obtain ⟨M,hM,HM⟩ := squared_cutoff_second_directional_bound e hf hC (fun x ↦ (hF x).1)
  let D₀ := |Real.log (heatNormalizingConstant q 1)|+R/2+2*(q:ℝ)
  let V := (volume : Measure (Coord d)).real (tsupport f)
  have hD₀ : 0 ≤ D₀ := by dsimp [D₀]; positivity
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  let C := 6*M*V*(D₀+(q:ℝ)/2)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro ε hε hε1 τ B Q _ a A
  have hτ : ContDiff ℝ ∞ τ := contDiff_const.mul (hf.pow 2)
  have mB : Measurable B := gaussianSourceEntropy_measurable κ hτ i
  have H := gaussianSourceEntropy_weakFlux_on_positive hΩ hv hD hκ hτ hR hDsq i mv
  have eU : Ω ∩ {x | 0 < τ x} = {x | 0 < f x} := by
    ext x
    constructor
    · intro hx
      by_contra hh
      have f0 : f x = 0 := le_antisymm (not_lt.mp hh) (hF x).1
      have pos : 0 < τ x := hx.2
      simp [τ,f0] at pos
    · intro hx
      change 0 < f x at hx
      exact ⟨hFΩ (subset_closure hx.ne'),by dsimp [τ]; exact mul_pos hε (sq_pos_of_pos hx)⟩
  rw [eU] at H
  have J := gaussianSourceEntropy_weighted_integrable hΩ.measurableSet hD.measurableSet
    hκ hR hDsq hf hC hFΩ hF hε hε1 i
  have JQ := gaussianSourceEntropyFlux_squaredWeight_integrable hΩ hv hD.measurableSet
    hκ hR hDsq hf hC hFΩ (fun x ↦ (hF x).1) hε i mv
  have ibp := entropy_cutoff_zero_boundary_ibp e hf hC (fun x ↦ (hF x).1)
    H hε.le mB.aestronglyMeasurable J.1 JQ
  refine ⟨by simpa only [neg_neg] using congrArg Neg.neg ibp,?_⟩
  have H₁ := norm_integral_le_of_norm_le (J.1.const_mul (6*ε*M)) (f := fun x ↦ A x*B x)
    (Eventually.of_forall (fun x ↦ by
      change |A x*B x| ≤ (6*ε*M)*(f x*|B x|)
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (HM ε hε.le x) (abs_nonneg _)).trans_eq (by ring)))
  rw [Real.norm_eq_abs,integral_const_mul] at H₁
  refine H₁.trans ((mul_le_mul_of_nonneg_left J.2 (show 0 ≤ 6*ε*M by positivity)).trans ?_)
  have T : |Real.log (heatNormalizingConstant q 1)|+R/2+(q:ℝ)+
      (q:ℝ)/2*(|Real.log ε|+2) ≤ (D₀+(q:ℝ)/2)*(1+|Real.log ε|) := by
    have := mul_nonneg hD₀ (abs_nonneg (Real.log ε))
    have K : 0 ≤ (q:ℝ)/2 := by positivity
    dsimp [D₀] at *
    nlinarith
  change (6*ε*M)*((|Real.log (heatNormalizingConstant q 1)|+R/2+(q:ℝ)+
      (q:ℝ)/2*(|Real.log ε|+2))*V) ≤ C*ε*(1+|Real.log ε|)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right T hV)
    (show 0 ≤ 6*ε*M by positivity)).trans_eq (by dsimp [C]; ring)

#print axioms gaussianSourceEntropy_zeroBoundary_and_log_bound
end
end WassersteinHarmonicMapUniqueness
