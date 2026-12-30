import MathProofs.DecisionStoppingTimingMeasureBayes
namespace DecisionStoppingTiming.MeasureCoupling
open MeasureTheory Set Filter
open scoped MeasureTheory ENNReal
noncomputable section
variable {X:Type*} [MeasurableSpace X]

def posteriorSign (a b:Measure X) (x:X):ℝ :=
  (a.rnDeriv (a+b) x).toReal-(b.rnDeriv (a+b) x).toReal
def posteriorCertainty (a b:Measure X) (x:X):ℝ:=|posteriorSign a b x|

theorem posteriorSign_measurable (a b:Measure X):Measurable (posteriorSign a b):=
  ((Measure.measurable_rnDeriv _ _).ennreal_toReal).sub ((Measure.measurable_rnDeriv _ _).ennreal_toReal)

theorem posterior_pair_bounds (a b:Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b]:
    ∀ᵐ x ∂(a+b), a.rnDeriv (a+b) x≤1 ∧ b.rnDeriv (a+b) x≤1 ∧
      a.rnDeriv (a+b) x+b.rnDeriv (a+b) x=1:=by
  have A:=Measure.rnDeriv_le_one_of_le (show a≤a+b from Measure.le_add_right le_rfl)
  have B:=Measure.rnDeriv_le_one_of_le (show b≤a+b from Measure.le_add_left le_rfl)
  have E:=((Measure.rnDeriv_add a b (a+b)).symm.trans (Measure.rnDeriv_self (a+b)))
  filter_upwards [A,B,E] with x A B E
  exact ⟨A,B,E⟩

theorem posteriorCertainty_bounds (a b:Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b]:
    ∀ᵐ x ∂(a+b),0≤posteriorCertainty a b x ∧ posteriorCertainty a b x≤1:=by
  filter_upwards [posterior_pair_bounds a b] with x H
  have A:=ENNReal.toReal_mono (by simp: (1:ℝ≥0∞)≠⊤) H.1
  have B:=ENNReal.toReal_mono (by simp: (1:ℝ≥0∞)≠⊤) H.2.1
  simp only [ENNReal.toReal_one] at A B
  unfold posteriorCertainty posteriorSign
  exact ⟨abs_nonneg _,abs_le.mpr ⟨by linarith [ENNReal.toReal_nonneg (a:=a.rnDeriv (a+b) x)],by linarith [ENNReal.toReal_nonneg (a:=b.rnDeriv (a+b) x)]⟩⟩

theorem posteriorCertainty_mean (a b:Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b]
    (T:(a+b) univ=1):
    (∫ x,posteriorCertainty a b x ∂(a+b))=1-2*(overlap a b).toReal:=by
  let μ:=a+b
  let f:=a.rnDeriv μ
  let g:=b.rnDeriv μ
  let h:X→ℝ≥0∞:=fun x=>min (f x) (g x)
  have H:∀ᵐ x ∂μ,posteriorCertainty a b x=1-2*(h x).toReal:=by
    filter_upwards [posterior_pair_bounds a b] with x L
    have F:f x≤1:=L.1
    have G:g x≤1:=L.2.1
    have A:f x≠⊤:=ne_top_of_le_ne_top (by simp) F
    have B:g x≠⊤:=ne_top_of_le_ne_top (by simp) G
    have E:(f x).toReal+(g x).toReal=1:=by
      rw [←ENNReal.toReal_add A B,show f x+g x=1 from L.2.2,ENNReal.toReal_one]
    change |(f x).toReal-(g x).toReal|=1-2*(min (f x) (g x)).toReal
    rcases le_total (f x) (g x) with Q|Q
    · rw [min_eq_left Q,abs_of_nonpos (sub_nonpos.mpr (ENNReal.toReal_mono B Q))]
      linarith
    · rw [min_eq_right Q,abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono A Q))]
      linarith
  have HM:Measurable h:=(Measure.measurable_rnDeriv _ _).min (Measure.measurable_rnDeriv _ _)
  have HB:∀ᵐ x ∂μ,h x≤1:=(posterior_pair_bounds a b).mono fun x L=>(min_le_left _ _).trans L.1
  have HI:Integrable (fun x=>(h x).toReal) μ:=by
    apply Integrable.of_bound HM.ennreal_toReal.aestronglyMeasurable 1
    filter_upwards [HB] with x B
    rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    simpa using ENNReal.toReal_mono (by simp: (1:ℝ≥0∞)≠⊤) B
  have IE:(∫ x,(h x).toReal ∂μ)=(overlap a b).toReal:=by
    rw [integral_toReal HM.aemeasurable (HB.mono fun x H=>lt_of_le_of_lt H (by simp))]
    unfold overlap
    rw [overlap_density]
    change _=(μ.withDensity h univ).toReal
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  rw [integral_congr_ae H,integral_sub (integrable_const _) (HI.const_mul _),integral_const_mul,IE]
  simp [μ,measureReal_def,T]

#print axioms posteriorCertainty_bounds
#print axioms posteriorCertainty_mean
end
end DecisionStoppingTiming.MeasureCoupling
