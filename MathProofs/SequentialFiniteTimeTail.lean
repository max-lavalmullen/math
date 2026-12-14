import MathProofs.SequentialCountMass
import MathProofs.SequentialTimeMesh
import MathProofs.SequentialSymmetricRiskTail

/-! Conditional large-strength localization for the full finite time average.
A fixed positive prior band and a positive game value exclude all large-strength
contacts, once the common band mass is established. -/
open scoped BigOperators Topology
open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem countOracle_abs_le {x : ℝ} (hx : x ∈ Set.Icc 0 1) (t k : ℕ) :
    |countOracle x t k| ≤ 1/2 := by
  rw [countOracle_eq_ratio,abs_div,abs_of_nonneg (countProbability_nonneg hx t k)]
  rcases (countProbability_nonneg hx t k).lt_or_eq with hp|hp
  · apply (div_le_iff₀ hp).mpr
    simpa [div_eq_mul_inv,mul_comm] using countFirst_bounded hx t k
  · rw [←hp,div_zero]
    norm_num

theorem terminalCountRisk_bounded {x : ℝ} (hx : x ∈ Set.Icc 0 1) (t : ℕ)
    {d : ℕ → ℝ} (hd : ∀ k ≤ t, d k ∈ Set.Icc (-(1:ℝ)/2) (1/2)) :
    terminalCountRisk t x d ∈ Set.Icc 0 1 := by
  unfold terminalCountRisk
  refine ⟨Finset.sum_nonneg (fun k _ ↦ mul_nonneg (countProbability_nonneg hx _ _) (sq_nonneg _)),?_⟩
  rw [←countProbability_sum_one x t]
  apply Finset.sum_le_sum
  intro k hk
  have hK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hd' : |d k| ≤ (1:ℝ)/2 := abs_le.mpr ⟨by linarith [(hd k hK).1],(hd k hK).2⟩
  have H := (abs_sub (countOracle x t k) (d k)).trans
    (add_le_add (countOracle_abs_le hx t k) hd')
  have H' : (countOracle x t k-d k)^2 ≤ 1 := by
    have HH := pow_le_pow_left₀ (abs_nonneg _) (show |countOracle x t k-d k| ≤ 1 by linarith) 2
    simpa [sq_abs] using HH
  simpa using mul_le_mul_of_nonneg_left H' (countProbability_nonneg hx t k)

private theorem ratio_meshDate_ge {T : ℕ} (hT : 0 < T) (s : ℝ) :
    s ≤ timeRatio T (meshDate T s) := by
  have hR : (0:ℝ) < T := by exact_mod_cast hT
  have H : (T:ℝ)*s ≤ (meshDate T s:ℝ) := Nat.le_ceil _
  exact (le_div_iff₀ hR).2 (by linarith)

theorem finiteRisk_large_strength_bound {T : ℕ} (hT : 0 < T)
    {a ℓ L δ η : ℝ} (ha : 0 ≤ a) (haU : a ≤ Real.sqrt (T:ℝ))
    (hℓ : 0 ≤ ℓ) (hη : 0 < η) (hδ : δ ∈ Set.Icc 0 1) (hTL : 2*L^2 ≤ (T:ℝ))
    (ν : ProbabilityMeasure (StrengthInterval (Real.sqrt (T:ℝ))))
    (hm : η ≤ (ν : Measure _).real (scaledStrengthBand (Real.sqrt (T:ℝ)) ℓ L))
    (d : ℕ → ℕ → ℝ) (hd : CountForecastAdmissible d)
    (he : ∀ t ∈ Finset.Icc 1 T, ∀ k ≤ t,
      d t k = finiteBayes (scaledFinitePrior T ν) t k) :
    finiteRisk T (localAccuracy T a) d ≤
      δ + Real.exp (-(a^2*δ)/8) + (η⁻¹*Real.exp (L^2-ℓ*a*δ/2))^2 := by
  have hR : (0:ℝ) < T := by exact_mod_cast hT
  have hx : localAccuracy T a ∈ Set.Icc 0 1 := ⟨div_nonneg ha (Real.sqrt_nonneg _),
    (div_le_one (Real.sqrt_pos.2 hR)).2 haU⟩
  let r (t : ℕ) := terminalCountRisk t (localAccuracy T a) (d t)
  let F (s : ℝ) := r (meshDate T s)
  let C := Real.exp (-(a^2*δ)/8)+(η⁻¹*Real.exp (L^2-ℓ*a*δ/2))^2
  have hC : 0 ≤ C := add_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have hF : Measurable F := measurable_meshStep T r
  have hB (s : ℝ) : F s ∈ Set.Icc 0 1 := terminalCountRisk_bounded hx _ (fun k _ ↦ hd _ k)
  have hint {l u : ℝ} (hlu : l ≤ u) : IntervalIntegrable F volume l u := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hlu).2
    apply (integrable_const (1:ℝ)).mono' hF.aestronglyMeasurable
    exact Eventually.of_forall fun s ↦ by rw [Real.norm_eq_abs,abs_of_nonneg (hB s).1]; exact (hB s).2
  have htail (s : ℝ) (hs : s ∈ Set.Ioo δ 1) : F s ≤ C := by
    have hS : s ∈ Set.Ioc (0:ℝ) 1 := ⟨hδ.1.trans_lt hs.1,hs.2.le⟩
    have hK := meshDate_mem hT hS
    have ht := Finset.mem_Icc.mp hK
    have hD : δ ≤ timeRatio T (meshDate T s) := hs.1.le.trans (ratio_meshDate_ge hT s)
    have H := terminalCountRisk_large_strength_bound hT ht.1 ha haU hℓ hη ht.2 hTL hδ.1 hD ν hm
      (d (meshDate T s)) (fun k _ ↦ hd _ k) (he _ hK)
    refine H.trans (add_le_add_right (Real.exp_le_exp.mpr ?_) _)
    linarith [mul_le_mul_of_nonneg_left hD (sq_nonneg a)]
  have hA : (∫ s in (0:ℝ)..δ, F s) ≤ δ := by
    have H := intervalIntegral.integral_mono_on hδ.1 (hint hδ.1)
      (intervalIntegrable_const (c := (1:ℝ))) (fun s _ ↦ (hB s).2)
    simpa using H
  have hB' : (∫ s in δ..1, F s) ≤ C := by
    have H := intervalIntegral.integral_mono_on_of_le_Ioo hδ.2 (hint hδ.2) (intervalIntegrable_const (c := C)) htail
    refine H.trans ?_
    rw [intervalIntegral.integral_const,smul_eq_mul]
    nlinarith [mul_nonneg hδ.1 hC]
  change (∑ t ∈ Finset.Icc 1 T, r t)/(T:ℝ) ≤ _
  rw [←meshStep_integral_eq hT r,←intervalIntegral.integral_add_adjacent_intervals (hint hδ.1) (hint hδ.2)]
  linarith

#print axioms finiteRisk_large_strength_bound
end
end MathProofs.SequentialRobustLearning
