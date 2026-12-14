import MathProofs.SequentialBernoulliMoments
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Barycenters and actual count forecasts for the original finite-strength priors. -/

open scoped BigOperators ENNReal Topology
open Set MeasureTheory
noncomputable section
namespace MathProofs.SequentialRobustLearning

open MathProofs.SequentialFiniteSaddle

def countHull (T : ℕ) : Set (Moments (CountIndex T)) :=
  convexHull ℝ (countMoments T '' Icc 0 1)

def priorMoments (T : ℕ) (μ : Measure ℝ) : Moments (CountIndex T) :=
  ∫ x, countMoments T x ∂μ

theorem strength_ae (μ : Measure ℝ) (hμ : FinitePrior μ) :
    ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := hμ.2

theorem countMoments_integrable (T : ℕ) (μ : Measure ℝ) (hμ : FinitePrior μ) :
    Integrable (countMoments T) μ := by
  letI := hμ.1
  have h := (continuousOn_countMoments T).integrableOn_compact (μ := μ) isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (strength_ae μ hμ)] at h

theorem priorMoments_mem (T : ℕ) (μ : Measure ℝ) (hμ : FinitePrior μ) :
    priorMoments T μ ∈ countHull T := by
  letI := hμ.1
  apply (convex_convexHull ℝ _).integral_mem
    (convexHull_compact_moments _ (isCompact_Icc.image_of_continuousOn
      (continuousOn_countMoments T))).isClosed _ (countMoments_integrable T μ hμ)
  filter_upwards [strength_ae μ hμ] with x hx
  exact subset_convexHull ℝ _ ⟨x,hx,rfl⟩

variable {ι : Type*} [Fintype ι]

def massCLM (i : ι) : Moments ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)

def firstCLM (i : ι) : Moments ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

def secondCLM : Moments ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

def riskCLM (d : ι → ℝ) : Moments ι →L[ℝ] ℝ :=
  secondCLM + (∑ i, ((d i)^2 • massCLM i - (2 * d i) • firstCLM i))

theorem riskCLM_apply (d : ι → ℝ) (P : Moments ι) :
    riskCLM d P = risk P d := by
  simp only [riskCLM, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, risk]
  change second P + _ = second P + _
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (d i)^2 * mass P i - (2 * d i) * first P i = _
  ring

theorem priorMoments_risk (T : ℕ) (μ : Measure ℝ) (hμ : FinitePrior μ)
    (d : CountIndex T → ℝ) :
    risk (priorMoments T μ) d = ∫ x, risk (countMoments T x) d ∂μ := by
  simpa only [riskCLM_apply, priorMoments] using
    ((riskCLM d).integral_comp_comm (countMoments_integrable T μ hμ)).symm

theorem priorMoments_report (T : ℕ) (μ : Measure ℝ) (hμ : FinitePrior μ)
    (j : CountIndex T) :
    report (priorMoments T μ) j = finiteBayes μ j.1.val j.2.val := by
  unfold finiteBayes report
  have hi := countMoments_integrable T μ hμ
  change firstCLM j (∫ x, countMoments T x ∂μ) /
    massCLM j (∫ x, countMoments T x ∂μ) = _
  rw [← (firstCLM j).integral_comp_comm hi, ← (massCLM j).integral_comp_comm hi]
  congr 1
  apply integral_congr_ae
  filter_upwards [strength_ae μ hμ] with x hx
  change countFirst x j.1.val j.2.val =
    countProbability x j.1.val j.2.val * countOracle x j.1.val j.2.val
  rw [countOracle_eq_ratio]
  by_cases h : countProbability x j.1.val j.2.val = 0
  · have hh := countFirst_bounded hx j.1.val j.2.val
    rw [h, zero_div] at hh
    simp [h, abs_eq_zero.mp (hh.antisymm (abs_nonneg _))]
  · field_simp [h]

theorem priorMoments_expectedRisk (T : ℕ) (μ : Measure ℝ) (hμ : FinitePrior μ)
    (d : ℕ → ℕ → ℝ) :
    (∫ x, finiteRisk T x d ∂μ) =
    risk (priorMoments T μ) (fun j ↦ d j.1.val j.2.val) / (T:ℝ) := by
  rw [priorMoments_risk _ _ hμ, ← integral_div]
  apply integral_congr_ae
  filter_upwards [strength_ae μ hμ] with x hx
  exact (risk_countMoments_normalized T hx d).symm

theorem priorMoments_bayesValue (T : ℕ) (μ : Measure ℝ) (hμ : FinitePrior μ) :
    finiteBayesValue T μ = value (priorMoments T μ) / (T:ℝ) := by
  rw [finiteBayesValue, priorMoments_expectedRisk _ _ hμ, value]
  congr 2
  funext j
  exact (priorMoments_report T μ hμ j).symm


theorem countHull_realized (T : ℕ) {P : Moments (CountIndex T)} (hP : P ∈ countHull T) :
    ∃ μ, FinitePrior μ ∧ priorMoments T μ = P := by
  classical
  unfold countHull at hP
  obtain ⟨J, inst, z, w, hz, _, hp, hw, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hP
  letI := inst
  have hx (i : J) : ∃ x ∈ Icc (0:ℝ) 1, countMoments T x = z i := hz ⟨i, rfl⟩
  choose x hx hxz using hx
  let ν (i : J) : Measure ℝ := ENNReal.ofReal (w i) • Measure.dirac (x i)
  let μ : Measure ℝ := ∑ i, ν i
  refine ⟨μ, ⟨⟨?_⟩, ?_⟩, ?_⟩
  · dsimp [μ]
    rw [Measure.finset_sum_apply _ _ Set.univ]
    simp only [ν, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hp i).le, hw, ENNReal.ofReal_one]
  · dsimp [μ]
    rw [Measure.finset_sum_apply _ _ (Icc (0:ℝ) 1)ᶜ]
    apply Finset.sum_eq_zero
    intro i _
    have hxi : x i ∉ (Icc (0:ℝ) 1)ᶜ := by simpa using hx i
    simp [ν, Measure.dirac_apply' _ measurableSet_Icc.compl, hxi]
  · unfold priorMoments μ
    rw [integral_finset_sum_measure]
    · rw [← hsum]
      apply Finset.sum_congr rfl
      intro i _
      rw [show ν i = _ from rfl, integral_smul_measure, integral_dirac,
        ENNReal.toReal_ofReal (hp i).le, hxz]
    · intro i _
      exact (show Integrable (countMoments T) (Measure.dirac (x i)) from
        integrable_dirac (by simp)).smul_measure (by simp)

end MathProofs.SequentialRobustLearning
