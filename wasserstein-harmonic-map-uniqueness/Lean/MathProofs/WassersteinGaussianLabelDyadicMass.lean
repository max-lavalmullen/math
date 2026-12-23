import MathProofs.WassersteinGaussianLabelDissipationInterval
import MathProofs.WassersteinGaussianSourceJointMeasurable

/-! Exact telescoping and summability of actual label heat
dissipation on the dyadic slabs after source integration. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff NNReal ENNReal BigOperators Interval
namespace WassersteinHarmonicMapUniqueness
noncomputable section

def dyadicHeatTime (n : ℕ) : ℝ := (1/2:ℝ)^n

theorem dyadicHeatTime_pos (n : ℕ) : 0 < dyadicHeatTime n := by
  unfold dyadicHeatTime
  positivity

theorem dyadicHeatTime_succ_le (n : ℕ) : dyadicHeatTime (n+1) ≤ dyadicHeatTime n := by
  unfold dyadicHeatTime
  rw [pow_succ]
  exact mul_le_of_le_one_right (by positivity) (by norm_num)

theorem realHeatLabelStatistic_source_measurable {d q : ℕ}
    (μ ν : Kernel (Coord d) (Coord q)) [IsMarkovKernel μ] [IsMarkovKernel ν] (t : ℝ) :
    Measurable (fun x ↦ realHeatLabelStatistic (μ x) (ν x) t) := by
  let v : Fin d → Phase d q → Coord q := fun _ _ ↦ 0
  -- In the degenerate zero-dimensional source the entire domain is a singleton.
  cases d with
  | zero =>
    let x₀ : Coord 0 := 0
    have eq : (fun x ↦ realHeatLabelStatistic (μ x) (ν x) t) =
        (fun _ : Coord 0 ↦ realHeatLabelStatistic (μ x₀) (ν x₀) t) := by
      funext x
      rw [Subsingleton.elim x x₀]
    rw [eq]
    exact measurable_const
  | succ n =>
    obtain ⟨mP,_⟩ := gaussianSourceDensity_and_deriv_measurable μ (fun _ ↦ t) contDiff_const v 0 measurable_const
    obtain ⟨mR,_⟩ := gaussianSourceDensity_and_deriv_measurable (equalKernel μ ν)
      (fun _ ↦ t) contDiff_const v 0 measurable_const
    have F : Measurable (fun p : Coord (n+1) × Coord q ↦
      ((1/2:ℝ)*realHeatDensity (μ p.1) t p.2)^2 /
        realHeatDensity (equalMixture (μ p.1) (ν p.1)) t p.2) := by
      simp only [← equalKernel_apply]
      exact ((mP.const_mul (1/2:ℝ)).pow_const 2).div mR
    exact F.stronglyMeasurable.integral_prod_right'.measurable

theorem realHeatLabelDissipation_dyadic_source_summable {d q : ℕ}
    (μ ν : Kernel (Coord d) (Coord q)) [IsMarkovKernel μ] [IsMarkovKernel ν]
    (U : Set (Coord d)) (hU : MeasurableSet U) (hUf : volume U ≠ ⊤)
    {R : ℝ} (hR : 0 ≤ R)
    (hμ : ∀ᵐ x ∂volume.restrict U, ∀ᵐ y ∂μ x, heatNormSq y ≤ R)
    (hM : ∀ᵐ x ∂volume.restrict U, ∀ᵐ y ∂equalMixture (μ x) (ν x), heatNormSq y ≤ R) :
    let d (n : ℕ) := ∫ x in U, ∫ t in dyadicHeatTime (n+1)..dyadicHeatTime n,
        realHeatLabelDissipation (μ x) (ν x) t
    (∀ n, 0 ≤ d n) ∧ Summable d := by
  intro dk
  let V := (volume : Measure (Coord d)).restrict U
  let F (n : ℕ) (x : Coord d) := realHeatLabelStatistic (μ x) (ν x) (dyadicHeatTime n)
  haveI : IsFiniteMeasure V := ⟨by rw [Measure.restrict_apply_univ]; exact hUf.lt_top⟩
  have hF (n : ℕ) (x : Coord d) : 0 ≤ F n x ∧ F n x ≤ 1 :=
    realHeatLabelStatistic_bounds (μ x) (ν x) (dyadicHeatTime_pos n)
  have I (n : ℕ) : Integrable (F n) V := by
    apply (integrable_const (1:ℝ)).mono'
      (realHeatLabelStatistic_source_measurable μ ν (dyadicHeatTime n)).aestronglyMeasurable
    exact Eventually.of_forall fun x ↦ by
      change |F n x| ≤ 1
      rw [abs_of_nonneg (hF n x).1]
      exact (hF n x).2
  have ae (n : ℕ) : ∀ᵐ x ∂V,
      (∫ t in dyadicHeatTime (n+1)..dyadicHeatTime n, realHeatLabelDissipation (μ x) (ν x) t) =
        (F (n+1) x-F n x)/2 := by
    filter_upwards [hμ,hM] with x a b
    exact (realHeatLabelDissipation_interval (μ x) (ν x) hR a b
      (dyadicHeatTime_pos _) (dyadicHeatTime_succ_le n)).2
  have ds (n : ℕ) : dk n = ((∫ x,F (n+1) x ∂V)-(∫ x,F n x ∂V))/2 := by
    change (∫ x,(∫ t in dyadicHeatTime (n+1)..dyadicHeatTime n,realHeatLabelDissipation (μ x) (ν x) t) ∂V) = _
    rw [integral_congr_ae (ae n),integral_div,integral_sub (I _) (I _)]
  have d0 (n : ℕ) : 0 ≤ dk n := by
    apply integral_nonneg_of_ae
    filter_upwards [hM] with x hx
    apply intervalIntegral.integral_nonneg (dyadicHeatTime_succ_le n)
    intro t ht
    exact (realHeatLabelDissipation_bound (μ x) (ν x) hx (dyadicHeatTime_pos _) ht.1).1
  refine ⟨d0,summable_of_sum_range_le (c:=V.real univ/2) d0 ?_⟩
  intro n
  simp_rw [ds]
  rw [← Finset.sum_div,Finset.sum_range_sub (fun n ↦ ∫ x,F n x ∂V)]
  have lo : 0 ≤ ∫ x,F 0 x ∂V := integral_nonneg fun x ↦ (hF 0 x).1
  have hi : (∫ x,F n x ∂V) ≤ V.real univ := by
    have P := integral_mono (I n) (integrable_const (1:ℝ)) (fun x ↦ (hF n x).2)
    simpa only [integral_const,smul_eq_mul,mul_one] using P
  exact (sub_le_self _ lo).trans hi |> fun J ↦ div_le_div_of_nonneg_right J (by norm_num)

#print axioms realHeatLabelDissipation_dyadic_source_summable
end
end WassersteinHarmonicMapUniqueness
