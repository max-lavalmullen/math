import MathProofs.SequentialActualCompactPosterior
import MathProofs.SequentialFiniteLocalizationBounds

/-! Quantitative small wrong-state posterior from positive prior mass on a
fixed strength band. The upper bound includes the perfectly revealing endpoint. -/
open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem finite_wrongState_ratio_le_one_closed {T t k : ℕ} {a : ℝ} (hT : 0 < T) (ht : 0 < t) (hk : k ≤ t)
    (ha : 0 ≤ a) (haU : a ≤ Real.sqrt (T:ℝ)) (hz : 0 ≤ normalizedCount t k) :
    relativeCount (localAccuracy T a) t k false ≤ 1 := by
  have hR : (0:ℝ) < T := by exact_mod_cast hT
  have hS := Real.sqrt_pos.2 hR
  rcases haU.lt_or_eq with h | h
  · apply finite_wrongState_ratio_le_one ht hk ha _ hz
    unfold localAccuracy
    rw [abs_of_nonneg (div_nonneg ha hS.le),div_lt_one hS]
    exact h
  · have hX : localAccuracy T a = 1 := by simp [localAccuracy,h,hS.ne']
    have hk0 : k ≠ 0 := by
      intro he
      have hrt : (0:ℝ) < t := by exact_mod_cast ht
      have hzz : normalizedCount t k < 0 := by
        unfold normalizedCount
        rw [he]
        push_cast
        simp only [mul_zero,zero_sub]
        exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hrt) (Real.sqrt_pos.2 hrt)
      exact (not_lt_of_ge hz) hzz
    rw [hX,relativeCount]
    norm_num [zero_pow hk0]

def scaledStrengthBand (A ℓ L : ℝ) : Set (StrengthInterval A) :=
  {a | (a:ℝ) ∈ Icc ℓ L}

theorem finite_prior_wrong_posterior_bound {T t k : ℕ} (hT : 0 < T) (ht : 0 < t) (hk : k ≤ t)
    {ℓ L δ η : ℝ} (hℓ : 0 ≤ ℓ) (hη : 0 < η)
    (hTt : t ≤ T) (hTL : 2*L^2 ≤ (T:ℝ)) (hδ : δ ≤ timeRatio T t)
    (hz : 0 ≤ normalizedCount t k)
    (ν : ProbabilityMeasure (StrengthInterval (Real.sqrt (T:ℝ))))
    (hm : η ≤ (ν : Measure _).real (scaledStrengthBand (Real.sqrt (T:ℝ)) ℓ L)) :
    let P := ∫ a : StrengthInterval (Real.sqrt (T:ℝ)), relativeCount (localAccuracy T (a:ℝ)) t k true ∂(ν : Measure _)
    let M := ∫ a : StrengthInterval (Real.sqrt (T:ℝ)), relativeCount (localAccuracy T (a:ℝ)) t k false ∂(ν : Measure _)
    0 < P+M ∧ M/(P+M) ≤ η⁻¹ * Real.exp (L^2-ℓ*Real.sqrt δ*normalizedCount t k) := by
  dsimp only
  let X := StrengthInterval (Real.sqrt (T:ℝ))
  letI : CompactSpace X := isCompact_iff_compactSpace.mp isCompact_Icc
  let U := (ν : Measure X)
  haveI : IsProbabilityMeasure U := by dsimp [U]; infer_instance
  let B := scaledStrengthBand (Real.sqrt (T:ℝ)) ℓ L
  let g (b : Bool) (a : X) := relativeCount (localAccuracy T (a:ℝ)) t k b
  let c := Real.exp (-L^2 + ℓ*Real.sqrt δ*normalizedCount t k)
  have hR : (0:ℝ) < T := by exact_mod_cast hT
  have hC : 0 < c := Real.exp_pos _
  have hB : MeasurableSet B := measurable_subtype_coe isClosed_Icc.measurableSet
  have hG (b : Bool) : Continuous (g b) := by
    have hx : Continuous (fun a : X ↦ localAccuracy T (a:ℝ)) :=
      (show Continuous (fun a : X ↦ (a:ℝ)) from continuous_subtype_val).div_const _
    have h1 : Continuous (fun _ : X ↦ (1:ℝ)) := continuous_const
    cases b
    · exact ((h1.add hx.neg).pow k).mul ((h1.sub hx.neg).pow (t-k))
    · exact ((h1.add hx).pow k).mul ((h1.sub hx).pow (t-k))
  have hGi (b : Bool) : Integrable (g b) U :=
    (hG b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hN (b : Bool) (a : X) : 0 ≤ g b a := by
    have hx : 0 ≤ localAccuracy T (a:ℝ) := div_nonneg a.2.1 (Real.sqrt_nonneg _)
    have hx' : localAccuracy T (a:ℝ) ≤ 1 := (div_le_one (Real.sqrt_pos.2 hR)).2 a.2.2
    cases b <;> simp [g,relativeCount] <;>
      exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  have hGpos (a : X) (ha : a ∈ B) : c ≤ g true a := by
    have hAL : (a:ℝ) ≤ L := ha.2
    have hsq : (a:ℝ)^2 ≤ L^2 := by nlinarith [a.2.1, mul_nonneg (sub_nonneg.mpr hAL) (show 0 ≤ L+(a:ℝ) by linarith [a.2.1])]
    apply finite_correctState_ratio_lower ht hTt hk hℓ ha.1 ha.2 hδ _ hz
    rw [localAccuracy,div_pow,Real.sq_sqrt hR.le,div_le_iff₀ hR]
    linarith
  have hM0 : 0 ≤ ∫ a, g false a ∂U := integral_nonneg (hN false)
  have hM1 : (∫ a, g false a ∂U) ≤ 1 := by
    have H := integral_mono (hGi false) (integrable_const (1:ℝ)) (fun a ↦
      finite_wrongState_ratio_le_one_closed hT ht hk a.2.1 a.2.2 hz)
    simpa using H
  have hP : η*c ≤ ∫ a, g true a ∂U := by
    calc
      _ ≤ U.real B*c := mul_le_mul_of_nonneg_right hm hC.le
      _ = ∫ _ : X in B, c ∂U := by
        change U.real B*c = ∫ _ : X, c ∂(U.restrict B)
        rw [integral_const,smul_eq_mul]
        congr 1
        change (U B).toReal = ((U.restrict B) univ).toReal
        rw [Measure.restrict_apply_univ]
      _ ≤ ∫ a in B, g true a ∂U :=
        integral_mono_ae (integrable_const c) (hGi true).restrict ((ae_restrict_iff' hB).2 (ae_of_all _ hGpos))
      _ ≤ ∫ a, g true a ∂U :=
        setIntegral_le_integral (hGi true) (ae_of_all _ (hN true))
  change 0 < (∫ a, g true a ∂U)+(∫ a, g false a ∂U) ∧
    (∫ a, g false a ∂U)/((∫ a, g true a ∂U)+(∫ a, g false a ∂U)) ≤ _
  have hProd : 0 < η*c := mul_pos hη hC
  have hD : η*c ≤ (∫ a, g true a ∂U)+(∫ a, g false a ∂U) := le_trans hP (le_add_of_nonneg_right hM0)
  refine ⟨hProd.trans_le hD,?_⟩
  calc
    _ ≤ 1/((∫ a, g true a ∂U)+(∫ a, g false a ∂U)) :=
      div_le_div_of_nonneg_right hM1 (hProd.le.trans hD)
    _ ≤ 1/(η*c) := one_div_le_one_div_of_le hProd hD
    _ = _ := by rw [one_div,mul_inv]; congr 1; dsimp [c]; rw [← Real.exp_neg]; congr 1; ring

#print axioms finite_wrongState_ratio_le_one_closed
#print axioms finite_prior_wrong_posterior_bound
end
end MathProofs.SequentialRobustLearning
