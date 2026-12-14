import MathProofs.SequentialPriorMoments
/-! Finite-horizon minimax equality, attainment and uniqueness at every observed count. -/

open scoped BigOperators Topology
open Set MeasureTheory
noncomputable section
namespace MathProofs.SequentialRobustLearning

open MathProofs.SequentialFiniteSaddle

def extendCount {T : ℕ} (d : CountIndex T → ℝ) (t k : ℕ) : ℝ :=
  if ht : t ∈ Finset.Icc 1 T then
    if hk : k < t+1 then d ⟨⟨t,ht⟩,⟨k,hk⟩⟩ else 0
  else 0

theorem extendCount_eq {T : ℕ} (d : CountIndex T → ℝ) (j : CountIndex T) :
    extendCount d j.1.val j.2.val = d j := by
  rcases j with ⟨⟨t,ht⟩,⟨k,hk⟩⟩
  simp [extendCount, ht, hk]

theorem countHull_bounded {T : ℕ} {P : Moments (CountIndex T)} (hP : P ∈ countHull T)
    (i : CountIndex T) : |first P i| ≤ mass P i / 2 := by
  apply bounded_on_hull _ _ _ hP i
  rintro _ ⟨x,hx,rfl⟩ j
  exact countFirst_bounded hx j.1.val j.2.val

theorem saddleReportAdmissible_count {T : ℕ} {P : Moments (CountIndex T)}
    (hP : P ∈ countHull T) (hp : ∀ j, 0 < mass P j) :
    CountForecastAdmissible (extendCount (report P)) := by
  have hb (j : CountIndex T) : report P j ∈ Icc (-(1:ℝ)/2) (1/2) := by
    rw [report, mem_Icc, le_div_iff₀ (hp j), div_le_iff₀ (hp j)]
    have h := abs_le.mp (countHull_bounded hP j)
    constructor <;> linarith only [h.1,h.2]
  intro t k
  unfold extendCount
  split_ifs with ht hk
  · exact hb ⟨⟨t,ht⟩,⟨k,hk⟩⟩
  all_goals exact ⟨by norm_num, by norm_num⟩

theorem continuousOn_finiteRisk (T : ℕ) (d : ℕ → ℕ → ℝ) :
    ContinuousOn (fun x ↦ finiteRisk T x d) (Icc 0 1) := by
  refine (((riskCLM (fun j : CountIndex T ↦ d j.1.val j.2.val)).continuous.comp_continuousOn
    (continuousOn_countMoments T)).div_const (T:ℝ)).congr ?_
  intro x hx
  change finiteRisk T x d = riskCLM (fun j : CountIndex T ↦ d j.1.val j.2.val) (countMoments T x) / (T:ℝ)
  rw [riskCLM_apply, risk_countMoments_normalized T hx]

def worstCountRisk (T : ℕ) (d : ℕ → ℕ → ℝ) : ℝ :=
  sSup ((fun x ↦ finiteRisk T x d) '' Icc 0 1)

theorem worstCountRisk_bounds (T : ℕ) (d : ℕ → ℕ → ℝ) :
    ∀ x ∈ Icc (0:ℝ) 1, finiteRisk T x d ≤ worstCountRisk T d := by
  have hc := isCompact_Icc.image_of_continuousOn (continuousOn_finiteRisk T d)
  exact fun x hx ↦ le_csSup hc.bddAbove ⟨x,hx,rfl⟩

theorem finite_expected_le_worst (T : ℕ) (μ : Measure ℝ) (hμ : FinitePrior μ)
    (d : ℕ → ℕ → ℝ) : (∫ x, finiteRisk T x d ∂μ) ≤ worstCountRisk T d := by
  letI := hμ.1
  have hi := (continuousOn_finiteRisk T d).integrableOn_compact (μ := μ) isCompact_Icc
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (strength_ae μ hμ)] at hi
  calc
    _ ≤ ∫ _ : ℝ, worstCountRisk T d ∂μ := by
      apply integral_mono_ae hi (integrable_const _)
      filter_upwards [strength_ae μ hμ] with x hx
      exact worstCountRisk_bounds T d x hx
    _ = _ := by simp

theorem finite_minimax_attained_unique (T : ℕ) (hT : 1 ≤ T) :
    ∃ (μ : Measure ℝ) (d : ℕ → ℕ → ℝ), FinitePrior μ ∧ CountForecastAdmissible d ∧
      finiteBayesValue T μ = finiteValue T ∧ worstCountRisk T d = finiteValue T ∧
      (∀ ν, FinitePrior ν → finiteBayesValue T ν ≤ finiteValue T) ∧
      (∀ j : CountIndex T, d j.1.val j.2.val = finiteBayes μ j.1.val j.2.val) ∧
      (∀ d', worstCountRisk T d' ≤ finiteValue T →
        ∀ j : CountIndex T, d' j.1.val j.2.val = d j.1.val j.2.val) := by
  obtain ⟨P, hP, hp, hrisk, hmin, huniq⟩ := bernoulli_moment_saddle T hT
  obtain ⟨μ, hμ, hμP⟩ := countHull_realized T hP
  let d := extendCount (report P)
  have hd := saddleReportAdmissible_count hP hp
  have hTpos : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  let V := value P / (T:ℝ)
  have hde : (fun j : CountIndex T ↦ d j.1.val j.2.val) = report P :=
    funext (extendCount_eq _)
  have hlow (f : ℕ → ℕ → ℝ) : V ≤ worstCountRisk T f := by
    refine (div_le_div_of_nonneg_right (hmin (fun j ↦ f j.1.val j.2.val)) hTpos.le).trans ?_
    rw [← hμP, ← priorMoments_expectedRisk T μ hμ f]
    exact finite_expected_le_worst T μ hμ f
  have hup : worstCountRisk T d ≤ V := by
    apply csSup_le
    · exact ⟨finiteRisk T 0 d, ⟨0,⟨le_rfl,by norm_num⟩,rfl⟩⟩
    rintro _ ⟨x,hx,rfl⟩
    change finiteRisk T x d ≤ V
    rw [← risk_countMoments_normalized T hx d, hde]
    exact div_le_div_of_nonneg_right (hrisk _ (subset_convexHull ℝ _ ⟨x,hx,rfl⟩)) hTpos.le
  have heq : worstCountRisk T d = V := hup.antisymm (hlow d)
  have hv : finiteValue T = V := by
    change sInf (worstCountRisk T '' {f | CountForecastAdmissible f}) = V
    have hmem : V ∈ worstCountRisk T '' {f | CountForecastAdmissible f} := ⟨d,hd,heq⟩
    have hbd : ∀ v ∈ worstCountRisk T '' {f | CountForecastAdmissible f}, V ≤ v := by
      rintro _ ⟨f,_,rfl⟩
      exact hlow f
    exact (csInf_le ⟨V,hbd⟩ hmem).antisymm (le_csInf ⟨V,hmem⟩ hbd)
  refine ⟨μ,d,hμ,hd,?_,heq.trans hv.symm,?_,?_,?_⟩
  · rw [priorMoments_bayesValue T μ hμ, hμP, hv]
  · intro ν hν
    rw [priorMoments_bayesValue T ν hν, hv]
    let Q := priorMoments T ν
    have hQ := priorMoments_mem T ν hν
    have hq (i : CountIndex T) : 0 ≤ mass Q i := by
      linarith [countHull_bounded hQ i, abs_nonneg (first Q i)]
    have hproj : value Q ≤ risk Q (report P) := by
      rw [risk_eq_value_add_of_bounded _ _ (countHull_bounded hQ)]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦
        div_nonneg (sq_nonneg _) (hq i))
    exact div_le_div_of_nonneg_right (hproj.trans (hrisk _ hQ)) hTpos.le
  · intro j
    exact (congrFun hde j).trans (hμP ▸ priorMoments_report T μ hμ j)
  · intro f hf j
    have hav := finite_expected_le_worst T μ hμ f
    rw [priorMoments_expectedRisk T μ hμ, hμP] at hav
    have hle := (div_le_div_iff_of_pos_right hTpos).mp (hav.trans (hf.trans_eq hv))
    have hreport := huniq _ (hle.antisymm (hmin _))
    exact (congrFun hreport j).trans (congrFun hde j).symm

#print axioms finite_minimax_attained_unique


theorem finiteBayes_value_le_expected (T : ℕ) (μ : Measure ℝ) (hμ : FinitePrior μ)
    (d : ℕ → ℕ → ℝ) :
    finiteBayesValue T μ ≤ ∫ x, finiteRisk T x d ∂μ := by
  rw [priorMoments_bayesValue T μ hμ, priorMoments_expectedRisk T μ hμ d]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hb := countHull_bounded (priorMoments_mem T μ hμ)
  rw [risk_eq_value_add_of_bounded _ _ hb]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦
    div_nonneg (sq_nonneg _) (by linarith [hb i, abs_nonneg (first (priorMoments T μ) i)]))

theorem finite_optimal_prior_on_contacts (T : ℕ) (μ : Measure ℝ)
    (hμ : FinitePrior μ) (hopt : finiteBayesValue T μ = finiteValue T)
    (d : ℕ → ℕ → ℝ) (hd : worstCountRisk T d = finiteValue T) :
    ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 ∧ finiteRisk T x d = finiteValue T := by
  letI := hμ.1
  have hi := (continuousOn_finiteRisk T d).integrableOn_compact (μ := μ) isCompact_Icc
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (strength_ae μ hμ)] at hi
  have hj : (∫ x, finiteRisk T x d ∂μ) = finiteValue T :=
    ((finite_expected_le_worst T μ hμ d).trans_eq hd).antisymm
      (hopt ▸ finiteBayes_value_le_expected T μ hμ d)
  have hnon : 0 ≤ᵐ[μ] (fun x ↦ finiteValue T - finiteRisk T x d) := by
    filter_upwards [strength_ae μ hμ] with x hx
    exact sub_nonneg.mpr ((worstCountRisk_bounds T d x hx).trans_eq hd)
  have hz : (∫ x, finiteValue T - finiteRisk T x d ∂μ) = 0 := by
    rw [integral_sub (integrable_const _) hi, hj]
    simp
  have ha := (integral_eq_zero_iff_of_nonneg_ae hnon ((integrable_const _).sub hi)).mp hz
  filter_upwards [strength_ae μ hμ, ha] with x hx hax
  exact ⟨hx, (sub_eq_zero.mp hax).symm⟩

#print axioms finiteBayes_value_le_expected
#print axioms finite_optimal_prior_on_contacts

end MathProofs.SequentialRobustLearning
