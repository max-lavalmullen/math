import MathProofs.SequentialFinitePriorTail

/-! The finite prior tail estimate is an estimate on the actual count forecast,
including priors that give mass to the perfectly revealing strength. -/
open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

private theorem countProduct_eq_first {x : ℝ} {t k : ℕ} (hx : x ∈ Icc 0 1) :
    countProbability x t k * countOracle x t k = countFirst x t k := by
  rw [countOracle_eq_ratio]
  by_cases h : countProbability x t k = 0
  · have hh := countFirst_bounded hx t k
    rw [h,zero_div] at hh
    simp [h,abs_eq_zero.mp (hh.antisymm (abs_nonneg _))]
  · field_simp [h]

private theorem actual_wrongState_formula {T t k : ℕ} (hT : 0 < T) (hk : k ≤ t)
    (ν : ProbabilityMeasure (StrengthInterval (Real.sqrt (T:ℝ)))) :
    let X := StrengthInterval (Real.sqrt (T:ℝ))
    let P := ∫ a : X, relativeCount (localAccuracy T (a:ℝ)) t k true ∂(ν : Measure _)
    let M := ∫ a : X, relativeCount (localAccuracy T (a:ℝ)) t k false ∂(ν : Measure _)
    0 < P+M →
    1/2 - finiteBayes (Measure.map (fun a : X ↦ localAccuracy T a) (ν : Measure _)) t k = M/(P+M) := by
  let X := StrengthInterval (Real.sqrt (T:ℝ))
  letI : CompactSpace X := isCompact_iff_compactSpace.mp isCompact_Icc
  let U := (ν : Measure X)
  let acc (a : X) := localAccuracy T (a:ℝ)
  let g (b : Bool) (a : X) := relativeCount (acc a) t k b
  let P := ∫ a : X, g true a ∂U
  let M := ∫ a : X, g false a ∂U
  change 0 < P+M → 1/2 - finiteBayes (Measure.map acc U) t k = M/(P+M)
  intro hD
  have hR : (0:ℝ) < T := by exact_mod_cast hT
  have hC : Continuous acc := (show Continuous (fun a : X ↦ (a:ℝ)) from continuous_subtype_val).div_const _
  have h1 : Continuous (fun _ : X ↦ (1:ℝ)) := continuous_const
  have hG (b : Bool) : Continuous (g b) := by
    cases b
    · exact ((h1.add hC.neg).pow k).mul ((h1.sub hC.neg).pow (t-k))
    · exact ((h1.add hC).pow k).mul ((h1.sub hC).pow (t-k))
  have hGi (b : Bool) : Integrable (g b) U :=
    (hG b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hN : Measurable (fun x : ℝ ↦ countOracle x t k) := by
    simp_rw [countOracle_eq_ratio]
    exact (continuous_countFirst t k).measurable.div (continuous_countProbability t k).measurable
  have hFp : 0 < fairCount t k := by
    rw [fairCount_formula t k hk]
    have hchoose : (0:ℝ) < (t.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
    positivity
  have hAd (a : X) : acc a ∈ Icc 0 1 :=
    ⟨div_nonneg a.2.1 (Real.sqrt_nonneg _),(div_le_one (Real.sqrt_pos.2 hR)).2 a.2.2⟩
  have hEq (a : X) (b : Bool) : countLikelihood (acc a) t k b = fairCount t k*g b a :=
    countLikelihood_eq_fair_mul_relative _ _ _ _ hk
  rw [finiteBayes,integral_map hC.measurable.aemeasurable
      (((continuous_countProbability t k).measurable.mul hN).aestronglyMeasurable),
    integral_map hC.measurable.aemeasurable (continuous_countProbability t k).aestronglyMeasurable]
  have hN' (a : X) : countProbability (acc a) t k * countOracle (acc a) t k =
      fairCount t k*(g true a-g false a)/4 := by
    rw [countProduct_eq_first (hAd a),countFirst,hEq,hEq]; ring
  have hD' (a : X) : countProbability (acc a) t k =
      fairCount t k*(g true a+g false a)/2 := by
    rw [countProbability,hEq,hEq]; ring
  simp_rw [hN',hD',integral_div,integral_const_mul,
    integral_sub (hGi true) (hGi false),integral_add (hGi true) (hGi false)]
  change 1/2 - (fairCount t k*(P-M)/4)/(fairCount t k*(P+M)/2) = M/(P+M)
  (field_simp [hD.ne',hFp.ne']; ring)

theorem finite_prior_forecast_tail {T t k : ℕ} (hT : 0 < T) (ht : 0 < t) (hk : k ≤ t)
    {ℓ L δ η : ℝ} (hℓ : 0 ≤ ℓ) (hη : 0 < η)
    (hTt : t ≤ T) (hTL : 2*L^2 ≤ (T:ℝ)) (hδ : δ ≤ timeRatio T t)
    (hz : 0 ≤ normalizedCount t k)
    (ν : ProbabilityMeasure (StrengthInterval (Real.sqrt (T:ℝ))))
    (hm : η ≤ (ν : Measure _).real (scaledStrengthBand (Real.sqrt (T:ℝ)) ℓ L)) :
    1/2 - finiteBayes (Measure.map (fun a : StrengthInterval (Real.sqrt (T:ℝ)) ↦
      localAccuracy T a) (ν : Measure _)) t k
      ≤ η⁻¹ * Real.exp (L^2-ℓ*Real.sqrt δ*normalizedCount t k) := by
  have H := finite_prior_wrong_posterior_bound hT ht hk hℓ hη hTt hTL hδ hz ν hm
  rw [actual_wrongState_formula hT hk ν H.1]
  exact H.2

#print axioms finite_prior_forecast_tail
end
end MathProofs.SequentialRobustLearning
