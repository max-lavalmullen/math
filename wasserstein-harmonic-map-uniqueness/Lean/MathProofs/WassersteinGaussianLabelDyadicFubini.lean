import MathProofs.WassersteinGaussianLabelJointTime

/-! Fubini puts the checked dyadic dissipation in the manuscript's
time-then-source order, with actual joint measurability and integrability. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Interval
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem realHeatLabelDissipation_fubini {d q : ℕ}
    (μ ν : Kernel (Coord d) (Coord q)) [IsMarkovKernel μ] [IsMarkovKernel ν]
    (U : Set (Coord d)) (hUf : volume U ≠ ⊤)
    {R : ℝ} (hM : ∀ᵐ x ∂volume.restrict U, ∀ᵐ y ∂equalMixture (μ x) (ν x), heatNormSq y ≤ R)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in U, ∫ t in a..b, realHeatLabelDissipation (μ x) (ν x) t) =
      ∫ t in a..b, ∫ x in U, realHeatLabelDissipation (μ x) (ν x) t := by
  let V := (volume : Measure (Coord d)).restrict U
  let W := (volume : Measure ℝ).restrict (Ioc a b)
  let Q (p : Coord d × ℝ) := realHeatLabelDissipationQuotient μ ν p.1 p.2
  haveI : IsFiniteMeasure V := ⟨by rw [Measure.restrict_apply_univ]; exact hUf.lt_top⟩
  haveI : IsFiniteMeasure W := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have iQ : Integrable Q (V.prod W) := by
    apply (integrable_const ((q:ℝ)*(Real.sqrt R/a)^2)).mono'
      (realHeatLabelDissipationQuotient_measurable μ ν).aestronglyMeasurable
    have fs : QuasiMeasurePreserving (Prod.fst : Coord d × ℝ → Coord d) (V.prod W) V :=
      quasiMeasurePreserving_fst
    have sn : QuasiMeasurePreserving (Prod.snd : Coord d × ℝ → ℝ) (V.prod W) W :=
      quasiMeasurePreserving_snd
    filter_upwards [fs.ae hM, sn.ae (ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet (Ioc a b)))] with p hp htb
    have htp : 0 < p.2 := ha.trans htb.1
    have B := realHeatLabelDissipation_bound (μ p.1) (ν p.1) hp ha htb.1.le
    change |Q p| ≤ _
    rw [show Q p = _ from realHeatLabelDissipationQuotient_agrees μ ν p.1 htp,abs_of_nonneg B.1]
    exact B.2
  have tgood : ∀ᵐ t ∂W, 0 < t :=
    (ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet (Ioc a b))).mono
      fun t ht ↦ ha.trans ht.1
  have L (x : Coord d) : (∫ t,realHeatLabelDissipation (μ x) (ν x) t ∂W) =
      ∫ t,Q (x,t) ∂W := integral_congr_ae
    (tgood.mono fun t ht ↦ (realHeatLabelDissipationQuotient_agrees μ ν x ht).symm)
  have R : ∀ᵐ t ∂W, (∫ x,realHeatLabelDissipation (μ x) (ν x) t ∂V) =
      ∫ x,Q (x,t) ∂V := tgood.mono fun t ht ↦
        integral_congr_ae (Eventually.of_forall fun x ↦ (realHeatLabelDissipationQuotient_agrees μ ν x ht).symm)
  simp only [intervalIntegral.integral_of_le hab]
  change (∫ x, (∫ t,realHeatLabelDissipation (μ x) (ν x) t ∂W) ∂V) =
    ∫ t, (∫ x,realHeatLabelDissipation (μ x) (ν x) t ∂V) ∂W
  rw [integral_congr_ae (Eventually.of_forall L),integral_congr_ae R]
  exact integral_integral_swap iQ

theorem realHeatLabelDissipation_dyadic_paper_summable {d q : ℕ}
    (μ ν : Kernel (Coord d) (Coord q)) [IsMarkovKernel μ] [IsMarkovKernel ν]
    (U : Set (Coord d)) (hU : MeasurableSet U) (hUf : volume U ≠ ⊤)
    {R : ℝ} (hR : 0 ≤ R)
    (hμ : ∀ᵐ x ∂volume.restrict U, ∀ᵐ y ∂μ x, heatNormSq y ≤ R)
    (hM : ∀ᵐ x ∂volume.restrict U, ∀ᵐ y ∂equalMixture (μ x) (ν x), heatNormSq y ≤ R) :
    let d (n : ℕ) := ∫ t in dyadicHeatTime (n+1)..dyadicHeatTime n,
      ∫ x in U, realHeatLabelDissipation (μ x) (ν x) t
    (∀ n, 0 ≤ d n) ∧ Summable d := by
  intro d
  have E (n : ℕ) : (∫ x in U, ∫ t in dyadicHeatTime (n+1)..dyadicHeatTime n,
      realHeatLabelDissipation (μ x) (ν x) t) = d n :=
    realHeatLabelDissipation_fubini μ ν U hUf hM (dyadicHeatTime_pos _) (dyadicHeatTime_succ_le n)
  simpa only [E] using realHeatLabelDissipation_dyadic_source_summable μ ν U hU hUf hR hμ hM

#print axioms realHeatLabelDissipation_dyadic_paper_summable
end
end WassersteinHarmonicMapUniqueness
