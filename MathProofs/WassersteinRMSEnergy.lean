import MathProofs.WassersteinObservationKinetic

/-! The exact coordinate RMS projection in the singular counterexample.
The estimate is for every coupling, so has no optimal-coupling or density assumption. -/
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

def coordinateRMS {q : ℕ} (μ : Measure (Coord q)) (j : Fin q) : ℝ :=
  Real.sqrt (∫ y,y j^2 ∂μ)

theorem real_RMS_sq_sub_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u v : X → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ((Real.sqrt (∫ x,u x^2 ∂μ)) - (Real.sqrt (∫ x,v x^2 ∂μ)))^2 ≤
      ∫ x,(u x-v x)^2 ∂μ := by
  let f := hu.toLp u
  let g := hv.toLp v
  have F : ‖f‖^2 = ∫ x,u x^2 ∂μ := by
    rw [l2_norm_sq_eq_integral_general]
    exact integral_congr_ae (hu.coeFn_toLp.mono fun x hx ↦ congrArg (fun z : ℝ ↦ z^2) hx)
  have G : ‖g‖^2 = ∫ x,v x^2 ∂μ := by
    rw [l2_norm_sq_eq_integral_general]
    exact integral_congr_ae (hv.coeFn_toLp.mono fun x hx ↦ congrArg (fun z : ℝ ↦ z^2) hx)
  have H : ‖f-g‖^2 = ∫ x,(u x-v x)^2 ∂μ := by
    rw [l2_norm_sq_eq_integral_general,← MemLp.toLp_sub hu hv]
    exact integral_congr_ae ((hu.sub hv).coeFn_toLp.mono fun x hx ↦ congrArg (fun z : ℝ ↦ z^2) hx)
  rw [← F,← G,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _),← H]
  have b := abs_norm_sub_norm_le f g
  simpa only [← sq,sq_abs] using mul_le_mul b b (abs_nonneg _) (norm_nonneg _)

theorem coordinateRMS_wassersteinSquared {q : ℕ}
    (μ ν : Measure (Coord q))
    (hμ : ∀ j : Fin q, MemLp (fun y : Coord q ↦ y j) 2 μ)
    (hν : ∀ j : Fin q, MemLp (fun y : Coord q ↦ y j) 2 ν) :
    ENNReal.ofReal (∑ j : Fin q, (coordinateRMS μ j-coordinateRMS ν j)^2) ≤
      wassersteinSquared μ ν := by
  unfold wassersteinSquared
  apply le_iInf
  rintro ⟨π,pμ,pν⟩
  let u (j : Fin q) (z : Coord q × Coord q) := z.1 j
  let v (j : Fin q) (z : Coord q × Coord q) := z.2 j
  have iu (j : Fin q) : MemLp (u j) 2 π :=
    (hμ j).comp_measurePreserving ⟨measurable_fst,pμ⟩
  have iv (j : Fin q) : MemLp (v j) 2 π :=
    (hν j).comp_measurePreserving ⟨measurable_snd,pν⟩
  have A (j : Fin q) : (∫ z,u j z^2 ∂π) = ∫ y,y j^2 ∂μ := by
    have m := ((measurable_pi_apply j : Measurable (fun y : Coord q ↦ y j)).pow_const 2)
    rw [← pμ,integral_map measurable_fst.aemeasurable m.aestronglyMeasurable]
  have B (j : Fin q) : (∫ z,v j z^2 ∂π) = ∫ y,y j^2 ∂ν := by
    have m := ((measurable_pi_apply j : Measurable (fun y : Coord q ↦ y j)).pow_const 2)
    rw [← pν,integral_map measurable_snd.aemeasurable m.aestronglyMeasurable]
  have C (j : Fin q) := real_RMS_sq_sub_le (iu j) (iv j)
  have D (j : Fin q) : (coordinateRMS μ j-coordinateRMS ν j)^2 ≤
      ∫ z,(u j z-v j z)^2 ∂π := by
    simpa only [coordinateRMS,A j,B j] using C j
  have ig (j : Fin q) : Integrable (fun z ↦ (u j z-v j z)^2) π :=
    (memLp_two_iff_integrable_sq ((iu j).sub (iv j)).aestronglyMeasurable).mp ((iu j).sub (iv j))
  have iG := integrable_finset_sum (μ:=π) Finset.univ (fun j _ ↦ ig j)
  change _ ≤ ∫⁻ z, ENNReal.ofReal (∑ j : Fin q,(u j z-v j z)^2) ∂π
  rw [← ofReal_integral_eq_lintegral_ofReal iG (Eventually.of_forall fun z ↦
    Finset.sum_nonneg fun j _ ↦ sq_nonneg (u j z-v j z)),integral_finset_sum _ (fun j _ ↦ ig j)]
  exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun j _ ↦ D j)

#print axioms coordinateRMS_wassersteinSquared
end
end WassersteinHarmonicMapUniqueness
