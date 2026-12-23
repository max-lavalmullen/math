import MathProofs.SequentialHistory

/-! Arbitrary state-independent randomized reports at observed histories.
Only the conditional action law at a given history enters additive regret,
so cross-date dependence of the forecaster's coins is immaterial. -/
open scoped BigOperators
open MeasureTheory Set Finset
namespace MathProofs.SequentialRobustLearning
noncomputable section

def reportInterval : Set ℝ := Icc (-(1:ℝ)/2) (1/2)

structure RandomHistoryPolicy where
  law : (t : ℕ) → History t → Measure ℝ
  probability : ∀ t h, IsProbabilityMeasure (law t h)
  supported : ∀ t h, ∀ᵐ r ∂law t h, r ∈ reportInterval

def randomMean (p : RandomHistoryPolicy) : HistoryReport :=
  fun t h ↦ ∫ r, r ∂p.law t h

def randomRisk (T : ℕ) (x : ℝ) (p : RandomHistoryPolicy) : ℝ :=
  (∑ t ∈ Icc 1 T, ∑ h : History t, historyProbability x t h *
    (∫ r, (historyOracle x t h - r)^2 ∂p.law t h)) / (T : ℝ)

def rawLikelihood_nonneg' {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (t k : ℕ) (s : Bool) :
    0 ≤ rawLikelihood x t k s := by
  obtain ⟨h0,h1⟩ := hx
  have hp₁ : 0 ≤ (1+x)/2 := by linarith
  have hp₂ : 0 ≤ 1-(1+x)/2 := by linarith
  have hp₃ : 0 ≤ (1-x)/2 := by linarith
  have hp₄ : 0 ≤ 1-(1-x)/2 := by linarith
  cases s <;> simp only [rawLikelihood,positiveBitChance,Bool.false_eq_true,↓reduceIte] <;> positivity

theorem historyOracle_mem {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (t : ℕ) (h : History t) :
    historyOracle x t h ∈ reportInterval := by
  let A := rawLikelihood x t h.card true
  let B := rawLikelihood x t h.card false
  have hA : 0 ≤ A := rawLikelihood_nonneg' hx _ _ _
  have hB : 0 ≤ B := rawLikelihood_nonneg' hx _ _ _
  change historyOracle x t h ∈ Icc (-(1:ℝ)/2) (1/2)
  simp only [historyOracle,historyLikelihood_eq_raw]
  change (A-B) / (2*(A+B)) ∈ Icc (-(1:ℝ)/2) (1/2)
  by_cases h : A+B = 0
  · norm_num [h]
  have hp : 0 < 2*(A+B) := mul_pos (by norm_num) (lt_of_le_of_ne (add_nonneg hA hB) (Ne.symm h))
  exact ⟨(le_div_iff₀ hp).2 (by linarith),(div_le_iff₀ hp).2 (by linarith)⟩

theorem historyProbability_sum_one (x : ℝ) (t : ℕ) :
    (∑ h : History t, historyProbability x t h) = 1 := by
  simp only [historyProbability, ← sum_div, sum_add_distrib, historyLikelihood_sum_one]
  norm_num

private theorem supported_report_integrable {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ r ∂ν, r ∈ reportInterval) :
    Integrable (fun r : ℝ ↦ r) ν := by
  apply (integrable_const (1/2 : ℝ)).mono' measurable_id.aestronglyMeasurable
  filter_upwards [hν] with r hr
  exact (abs_le.mpr (show -(1/2:ℝ) ≤ r ∧ r ≤ 1/2 by simpa [reportInterval,neg_div] using hr))

private theorem supported_report_square_integrable {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ r ∂ν, r ∈ reportInterval) (a : ℝ) :
    Integrable (fun r : ℝ ↦ (a-r)^2) ν := by
  apply (integrable_const ((|a|+1/2)^2)).mono'
    (((measurable_const.sub measurable_id).pow_const 2).aestronglyMeasurable)
  filter_upwards [hν] with r hr
  have hb : |r| ≤ 1/2 := abs_le.mpr (by simpa [reportInterval,neg_div] using hr)
  change ‖(a-r)^2‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs (a-r)]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub a r).trans (add_le_add_left hb _)) 2

theorem mean_report_mem {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ r ∂ν, r ∈ reportInterval) :
    (∫ r, r ∂ν) ∈ reportInterval := by
  have hg := supported_report_integrable hν
  constructor
  · simpa using integral_mono_ae (integrable_const (-(1:ℝ)/2)) hg (hν.mono fun _ h ↦ h.1)
  · simpa using integral_mono_ae hg (integrable_const (1/2:ℝ)) (hν.mono fun _ h ↦ h.2)

theorem report_risk_decomposition {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ r ∂ν, r ∈ reportInterval) (a : ℝ) :
    let m := ∫ r, r ∂ν
    (∫ r, (a-r)^2 ∂ν) = (a-m)^2 + ∫ r, (r-m)^2 ∂ν := by
  let m := ∫ r, r ∂ν
  have hg := supported_report_integrable hν
  have hlin : (∫ r, (r-m) ∂ν) = 0 := by
    rw [integral_sub hg (integrable_const m),integral_const]
    simp [m]
  have hV : Integrable (fun r ↦ (r-m)^2) ν := by
    simpa only [show ∀ r : ℝ, (m-r)^2 = (r-m)^2 from fun r ↦ by ring] using
      supported_report_square_integrable hν m
  have HR (r : ℝ) : (a-r)^2 = (a-m)^2 + (r-m)^2 - (2*(a-m))*(r-m) := by ring
  rw [show (fun r : ℝ ↦ (a-r)^2) = (fun r ↦ (a-m)^2 + (r-m)^2 - (2*(a-m))*(r-m)) from funext HR]
  have hLin : Integrable (fun r : ℝ ↦ (2*(a-m))*(r-m)) ν :=
    (hg.sub (integrable_const m)).const_mul _
  have hP : Integrable (fun r : ℝ ↦ (a-m)^2 + (r-m)^2) ν := (integrable_const _).add hV
  change _ = (a-m)^2 + ∫ r, (r-m)^2 ∂ν
  rw [integral_sub hP hLin, integral_add (integrable_const ((a-m)^2)) hV,
    integral_const, integral_const_mul,hlin]
  simp

theorem randomMean_admissible (p : RandomHistoryPolicy) :
    HistoryForecastAdmissible (randomMean p) := by
  intro t h
  haveI := p.probability t h
  exact mean_report_mem (p.supported t h)

theorem randomRisk_ge_ordered (T : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (p : RandomHistoryPolicy) :
    orderedRisk T x (randomMean p) ≤ randomRisk T x p := by
  unfold orderedRisk randomRisk
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro t _
  apply sum_le_sum
  intro h _
  haveI := p.probability t h
  have hprob : 0 ≤ historyProbability x t h := by
    rw [historyProbability_eq_raw]; exact rawProbability_nonneg hx _ _
  have H := report_risk_decomposition (p.supported t h) (historyOracle x t h)
  change _ ≤ historyProbability x t h * _
  apply mul_le_mul_of_nonneg_left _ hprob
  rw [H]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

theorem random_to_count_domination (T : ℕ) (p : RandomHistoryPolicy) :
    CountForecastAdmissible (orderAveraged (randomMean p)) ∧
      ∀ x ∈ Icc (0:ℝ) 1, finiteRisk T x (orderAveraged (randomMean p)) ≤ randomRisk T x p :=
  ⟨orderAveraged_admissible (randomMean_admissible p),
    fun _ hx ↦ (orderedRisk_ge_count T hx _).trans (randomRisk_ge_ordered T hx p)⟩

def countAsRandom (f : ℕ → ℕ → ℝ) (hf : CountForecastAdmissible f) : RandomHistoryPolicy where
  law t h := Measure.dirac (f t h.card)
  probability _ _ := inferInstance
  supported t h := by
    exact (ae_dirac_iff (measurableSet_Icc (a := (-(1:ℝ)/2)))).mpr (hf t h.card)

theorem countAsRandom_exact (T : ℕ) (x : ℝ) (f : ℕ → ℕ → ℝ) (hf : CountForecastAdmissible f) :
    randomRisk T x (countAsRandom f hf) = finiteRisk T x f := by
  unfold randomRisk
  simp only [countAsRandom,integral_dirac]
  exact orderedRisk_count_exact T x f

theorem randomRisk_le_one (T : ℕ) (hT : 1 ≤ T) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (p : RandomHistoryPolicy) : randomRisk T x p ≤ 1 := by
  have hpos : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  unfold randomRisk
  apply (div_le_iff₀ hpos).2
  rw [one_mul]
  calc
    _ ≤ ∑ t ∈ Icc 1 T, (1:ℝ) := by
      apply sum_le_sum
      intro t _
      conv_rhs => rw [← historyProbability_sum_one x t]
      apply sum_le_sum
      intro h _
      haveI := p.probability t h
      have hprob : 0 ≤ historyProbability x t h := by
        rw [historyProbability_eq_raw]; exact rawProbability_nonneg hx _ _
      have hA := historyOracle_mem hx t h
      have H := integral_mono_ae (supported_report_square_integrable (p.supported t h) _)
        (integrable_const (1:ℝ)) ((p.supported t h).mono fun r hr ↦ by
          obtain ⟨ha₀,ha₁⟩ := hA
          obtain ⟨hr₀,hr₁⟩ := hr
          change -(1:ℝ)/2 ≤ historyOracle x t h at ha₀
          change historyOracle x t h ≤ 1/2 at ha₁
          change -(1:ℝ)/2 ≤ r at hr₀
          change r ≤ 1/2 at hr₁
          have hab : |historyOracle x t h-r| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
          change (historyOracle x t h-r)^2 ≤ 1
          rw [← sq_abs (historyOracle x t h-r)]
          nlinarith [abs_nonneg (historyOracle x t h-r)])
      simpa using mul_le_mul_of_nonneg_left H hprob
    _ = _ := by simp

def randomHistoryValue (T : ℕ) : ℝ :=
  sInf (Set.range (fun p : RandomHistoryPolicy ↦ sSup ((fun x ↦ randomRisk T x p) '' Icc 0 1)))

theorem randomHistoryValue_eq_finiteValue (T : ℕ) (hT : 1 ≤ T) :
    randomHistoryValue T = finiteValue T := by
  have low (p : RandomHistoryPolicy) :
      finiteValue T ≤ sSup ((fun x ↦ randomRisk T x p) '' Icc 0 1) := by
    obtain ⟨hD,hcmp⟩ := random_to_count_domination T p
    have hR : BddAbove ((fun x ↦ randomRisk T x p) '' Icc 0 1) := by
      refine ⟨1,?_⟩
      rintro _ ⟨x,hx,rfl⟩
      exact randomRisk_le_one T hT hx p
    have hlow := finite_expected_le_worst
    have hV : finiteValue T ≤ worstCountRisk T (orderAveraged (randomMean p)) := by
      obtain ⟨μ,_,hμ,_,he,_,_,_,_⟩ := finite_minimax_attained_unique T hT
      exact he.symm.le.trans ((finiteBayes_value_le_expected T μ hμ _).trans
        (finite_expected_le_worst T μ hμ _))
    refine hV.trans (csSup_le ?_ ?_)
    · exact ⟨_,⟨0,⟨le_rfl,by norm_num⟩,rfl⟩⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact (hcmp x hx).trans (le_csSup hR ⟨x,hx,rfl⟩)
  obtain ⟨_,d,_,hd,_,hOpt,_,_,_⟩ := finite_minimax_attained_unique T hT
  have hEq (x : ℝ) : randomRisk T x (countAsRandom d hd) = finiteRisk T x d := countAsRandom_exact T x d hd
  have hmem : finiteValue T ∈ Set.range
      (fun p : RandomHistoryPolicy ↦ sSup ((fun x ↦ randomRisk T x p) '' Icc 0 1)) := by
    refine ⟨countAsRandom d hd,?_⟩
    simp_rw [hEq]
    exact hOpt
  have hbd : ∀ v ∈ Set.range
      (fun p : RandomHistoryPolicy ↦ sSup ((fun x ↦ randomRisk T x p) '' Icc 0 1)), finiteValue T ≤ v := by
    rintro _ ⟨p,rfl⟩
    exact low p
  exact (csInf_le ⟨_,hbd⟩ hmem).antisymm (le_csInf ⟨_,hmem⟩ hbd)

#print axioms report_risk_decomposition
#print axioms random_to_count_domination
#print axioms randomHistoryValue_eq_finiteValue
end
end MathProofs.SequentialRobustLearning
