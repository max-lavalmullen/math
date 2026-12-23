import MathProofs.SequentialFixedPriorValue
import MathProofs.SequentialFiniteContactLocalization

/-! Embed a fixed compact prior in the growing finite interval without changing
its scaled finite law or its mass on any fixed band. -/
open scoped Topology
open Filter Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

def widenStrength {A B : ℝ} (h : A ≤ B) (a : StrengthInterval A) : StrengthInterval B :=
  ⟨a, a.2.1, a.2.2.trans h⟩

theorem measurable_widenStrength {A B : ℝ} (h : A ≤ B) : Measurable (widenStrength h) :=
  measurable_subtype_coe.subtype_mk

def widenPrior {A B : ℝ} (h : A ≤ B) (ν : ProbabilityMeasure (StrengthInterval A)) :
    ProbabilityMeasure (StrengthInterval B) :=
  ν.map (measurable_widenStrength h).aemeasurable

theorem scaledFinitePrior_widenPrior {A B : ℝ} (h : A ≤ B)
    (ν : ProbabilityMeasure (StrengthInterval A)) (T : ℕ) :
    scaledFinitePrior T (widenPrior h ν) = scaledFinitePrior T ν := by
  unfold scaledFinitePrior
  rw [widenPrior,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (show Measurable (fun a : StrengthInterval B ↦ localAccuracy T a) from measurable_subtype_coe.div_const _) (measurable_widenStrength h)]
  rfl

theorem widenPrior_band {A B ℓ L : ℝ} (h : A ≤ B) (ν : ProbabilityMeasure (StrengthInterval A)) :
    (widenPrior h ν : Measure _).real (scaledStrengthBand B ℓ L) =
      (ν : Measure _).real (scaledStrengthBand A ℓ L) := by
  have hS : MeasurableSet (scaledStrengthBand B ℓ L) :=
    isClosed_Icc.measurableSet.preimage measurable_subtype_coe
  rw [measureReal_def,measureReal_def,widenPrior,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_widenStrength h) hS]
  rfl

theorem finiteBayes_onDates_admissible {T : ℕ} (hT : 0 < T) {A : ℝ}
    (hsmall : |A*localAccuracy T 1| < 1)
    (ν : ProbabilityMeasure (StrengthInterval A)) {t k : ℕ}
    (ht : t ∈ Finset.Icc 1 T) (hk : k ≤ t) :
    finiteBayes (scaledFinitePrior T ν) t k ∈ Icc (-(1:ℝ)/2) (1/2) := by
  rw [scaledFinitePrior,compactKernelPosterior_eq_finite ν hT.ne' (Finset.mem_Icc.mp ht).1 hk
    (compactPrior_localAccuracy_small hsmall)]
  simpa only [mem_Icc, neg_div] using abs_le.mp (compactKernelPosterior_abs_le ν (timeRatio T t) (normalizedCount t k) (localAccuracy T 1) hsmall)

theorem fixedPrior_eventually_tail_lt {A ℓ L η v : ℝ}
    (ν : ProbabilityMeasure (StrengthInterval A)) (hℓ : 0 < ℓ) (hη : 0 < η) (hv : 0 < v)
    (hm : η ≤ (ν : Measure _).real (scaledStrengthBand A ℓ L)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ T : ℕ in atTop, ∀ a ∈ Icc M (Real.sqrt (T:ℝ)),
      finiteRisk T (localAccuracy T a) (finiteBayes (scaledFinitePrior T ν)) < v := by
  obtain ⟨M,hM,H⟩ := finiteRisk_contact_localization hℓ hη hv (L := L)
  refine ⟨M,hM,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ), compactPrior_eventually_small (A := A),
    eventually_ge_atTop ⌈max (A^2) (2*L^2)⌉₊] with T hT hsmall hTL a ha
  have hN : max (A^2) (2*L^2) ≤ (T:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hTL)
  have hW : A ≤ Real.sqrt (T:ℝ) := le_trans (le_abs_self A)
    (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt ((le_max_left _ _).trans hN))
  let d (t k : ℕ) : ℝ := if t ∈ Finset.Icc 1 T ∧ k ≤ t
    then finiteBayes (scaledFinitePrior T ν) t k else 0
  have hd : CountForecastAdmissible d := by
    intro t k
    by_cases h : t ∈ Finset.Icc 1 T ∧ k ≤ t
    · simpa only [d,if_pos h] using finiteBayes_onDates_admissible hT hsmall ν h.1 h.2
    · simp only [d,if_neg h]
      norm_num
  have he (t : ℕ) (ht : t ∈ Finset.Icc 1 T) (k : ℕ) (hk : k ≤ t) :
      d t k = finiteBayes (scaledFinitePrior T ν) t k := if_pos ⟨ht,hk⟩
  have hr : finiteRisk T (localAccuracy T a) d =
      finiteRisk T (localAccuracy T a) (finiteBayes (scaledFinitePrior T ν)) := by
    unfold finiteRisk
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    apply Finset.sum_congr rfl
    intro k hk
    rw [he t ht k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  rw [←hr]
  refine H T hT ((le_max_right _ _).trans hN) (widenPrior hW ν)
    ((widenPrior_band hW ν).symm ▸ hm) d hd (fun t ht k hk ↦ ?_) a ha.1 ha.2
  rw [scaledFinitePrior_widenPrior hW]
  exact he t ht k hk

#print axioms fixedPrior_eventually_tail_lt
end
end MathProofs.SequentialRobustLearning
