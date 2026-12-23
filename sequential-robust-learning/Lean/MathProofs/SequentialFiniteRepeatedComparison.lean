import MathProofs.SequentialFiniteTerminalExcess
import MathProofs.SequentialFixedPriorValue
import MathProofs.SequentialOptimalBand

/-! The finite repeated-terminal comparison follows from a direct
quantitative discrepancy on a fixed fraction of early dates. -/
open scoped Topology BigOperators
open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 2400000

theorem scaledFinitePrior_of_scaledGaussian_twoPoint {A b w : ℝ}
    (ν : ProbabilityMeasure (StrengthInterval A))
    (h : scaledGaussianPrior ν = twoPointPrior b w) (T : ℕ) :
    scaledFinitePrior T ν = twoPointPrior (localAccuracy T b) w := by
  have hm : Measurable (localAccuracy T) := measurable_id.div_const _
  have he : scaledFinitePrior T ν = Measure.map (localAccuracy T) (scaledGaussianPrior ν) := by
    unfold scaledFinitePrior scaledGaussianPrior
    rw [Measure.map_map hm measurable_subtype_coe]
    rfl
  rw [he,h,twoPointPrior,twoPointPrior,Measure.map_add _ _ hm,Measure.map_smul,Measure.map_smul,
    Measure.map_dirac hm,Measure.map_dirac hm,show localAccuracy T 0 = 0 by simp [localAccuracy]]

theorem finitePrior_twoPoint {x w : ℝ} (hx : x ∈ Icc 0 1) (hw : w ∈ Icc 0 1) :
    FinitePrior (twoPointPrior x w) := by
  constructor
  · constructor
    simp only [twoPointPrior,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul,mul_one]
    rw [←ENNReal.ofReal_add (sub_nonneg.mpr hw.2) hw.1,sub_add_cancel,ENNReal.ofReal_one]
  · simp [twoPointPrior,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply',
      measurableSet_Icc.compl,show (0:ℝ) ∈ Icc 0 1 by simp,hx]

theorem expected_finiteRisk_twoPoint_dates {x w : ℝ} (hw : w ∈ Icc 0 1) (T : ℕ)
    (d : ℕ → ℕ → ℝ) :
    (∫ a : ℝ, finiteRisk T a d ∂twoPointPrior x w) =
      (∑ t ∈ Finset.Icc 1 T, twoPointTerminalRisk x w t (d t))/(T:ℝ) := by
  rw [integral_twoPointPrior _ _ hw.1 hw.2]
  unfold finiteRisk twoPointTerminalRisk terminalCountRisk
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  ring

theorem earlyDates_card_fraction {n T : ℕ} (hn : 0 < n) (hT : 20*n ≤ T) :
    T ≤ 2*n*(Finset.Icc 9 (T/n)).card := by
  have hQ : 20 ≤ T/n := (Nat.le_div_iff_mul_le hn).2 hT
  have hMod := Nat.mod_lt T hn
  have hDec := Nat.mod_add_div T n
  have hLt : T ≤ n*(T/n+1) := by rw [Nat.mul_succ]; omega
  calc
    _ ≤ n*(T/n+1) := hLt
    _ ≤ n*(2*(T/n+1-9)) := Nat.mul_le_mul_left n (by omega)
    _ = _ := by rw [Nat.card_Icc]; ring

theorem repeatedTerminal_strict_liminf_of_twoPoint_saddle {A b w V : ℝ}
    (ν : ProbabilityMeasure (StrengthInterval A)) (hb : 0 < b) (hw : w ∈ Ioo 0 1)
    (hRep : scaledGaussianPrior ν = twoPointPrior b w)
    (hV : gaussianBayesValue (scaledGaussianPrior ν) = V)
    (d : ℕ → ℕ → ℝ) (hd : ∀ t > 0, IsCountTerminalMinimax t (d t)) :
    V < liminf (repeatTerminalWorstCase d) atTop := by
  let ε := Real.exp (-9)/1024
  have hε : 0 < ε := by dsimp [ε]; positivity
  let F (z : ℝ) := (w/(4*(1-w)))^2 * (2*(Real.exp z-1+z))
  have hF : Continuous F :=
    continuous_const.mul (continuous_const.mul ((Real.continuous_exp.sub continuous_const).add continuous_id))
  have hF0 : F 0 = 0 := by simp [F]
  have hL : Tendsto (fun n : ℕ ↦ F ((b^2)*(1/(n:ℝ)))) atTop (𝓝 0) := by
    have H := hF.continuousAt.tendsto.comp (tendsto_one_div_atTop_nhds_zero_nat.const_mul (b^2))
    rw [mul_zero,hF0] at H
    exact H
  obtain ⟨n,hn,hnSmall⟩ := ((eventually_gt_atTop (0:ℕ)).and (hL.eventually (gt_mem_nhds hε))).exists
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let e := (1-w)*ε
  let c := e/(2*(n:ℝ))
  have he : 0 < e := mul_pos (sub_pos.mpr hw.2) hε
  have hc : 0 < c := div_pos he (by positivity)
  have hLarge : ∀ᶠ T : ℕ in atTop, b ≤ Real.sqrt (T:ℝ) := by
    filter_upwards [eventually_ge_atTop (⌈b^2⌉₊)] with T hT
    have H : b^2 ≤ (T:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hT)
    rw [← abs_of_nonneg hb.le,←Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt H
  have hBayes := finiteBayesValue_fixedCompactPrior_tendsto ν
  rw [hV] at hBayes
  have hGap : ∀ᶠ T : ℕ in atTop, V+c/2 ≤ repeatTerminalWorstCase d T := by
    filter_upwards [hLarge,eventually_ge_atTop (20*n),eventually_gt_atTop (0:ℕ),
      hBayes.eventually (lt_mem_nhds (show V-c/2 < V by linarith))] with T hBT hTn hT hBayesT
    have hT' : (0:ℝ) < T := by exact_mod_cast hT
    have hs : 0 < Real.sqrt (T:ℝ) := Real.sqrt_pos.2 hT'
    let x := localAccuracy T b
    have hx : x ∈ Icc 0 1 := ⟨div_nonneg hb.le hs.le,(div_le_one hs).2 hBT⟩
    let μ := twoPointPrior x w
    let f := finiteBayes μ
    have hEQ : scaledFinitePrior T ν = μ := scaledFinitePrior_of_scaledGaussian_twoPoint ν hRep T
    let s := Finset.Icc 9 (T/n)
    let E (t : ℕ) := twoPointTerminalRisk x w t (d t) - twoPointTerminalRisk x w t (f t)
    have hSub : s ⊆ Finset.Icc 1 T := by
      intro t ht
      have hM := Finset.mem_Icc.mp ht
      exact Finset.mem_Icc.mpr ⟨by omega,hM.2.trans (Nat.div_le_self T n)⟩
    have hLo (t : ℕ) (ht : t ∈ s) : e ≤ E t := by
      have ht' := Finset.mem_Icc.mp ht
      have htpos : 0 < t := by omega
      have htn : t*n ≤ T := (Nat.le_div_iff_mul_le hn).1 ht'.2
      have htn' : (t:ℝ)*(n:ℝ) ≤ T := by exact_mod_cast htn
      have hRel : (t:ℝ)*x^2 ≤ b^2*(1/(n:ℝ)) := by
        change (t:ℝ)*(b/Real.sqrt (T:ℝ))^2 ≤ b^2*(1/(n:ℝ))
        rw [div_pow,Real.sq_sqrt hT'.le,←mul_div_assoc]
        have hh : (t:ℝ)/(T:ℝ) ≤ 1/(n:ℝ) := (div_le_div_iff₀ hT' hn').2 (by simpa only [one_mul] using htn')
        have H := mul_le_mul_of_nonneg_right hh (sq_nonneg b)
        convert H using 1 <;> ring
      have hFmono : Monotone F := by
        intro u v huv
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        linarith only [Real.exp_le_exp.mpr huv,huv]
      have hSmall : F ((t:ℝ)*x^2) ≤ ε := ((hFmono hRel).trans_lt hnSmall).le
      exact twoPoint_terminal_excess_early hx hw ht'.1 (hd t htpos) hSmall
    have hAll : c ≤ (∑ t ∈ Finset.Icc 1 T, E t)/(T:ℝ) := by
      have hN (t : ℕ) : 0 ≤ E t := twoPoint_terminal_excess_nonneg hx hw t (d t)
      have hC := earlyDates_card_fraction hn hTn
      have hC' : (T:ℝ) ≤ 2*(n:ℝ)*(s.card:ℝ) := by exact_mod_cast hC
      have hsum : (s.card:ℝ)*e ≤ ∑ t ∈ Finset.Icc 1 T, E t := by
        calc
          _ = ∑ t ∈ s, e := by simp
          _ ≤ ∑ t ∈ s, E t := Finset.sum_le_sum hLo
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun t _ _ ↦ hN t)
      apply (le_div_iff₀ hT').2
      apply le_trans _ hsum
      dsimp [c]
      have hnc : 0 < 2*(n:ℝ) := by positivity
      calc
        _ = e*T/(2*(n:ℝ)) := by ring
        _ ≤ (s.card:ℝ)*e := (div_le_iff₀ hnc).2 (by nlinarith only [mul_le_mul_of_nonneg_left hC' he.le])
    have hRisk := finite_expected_le_worst T μ (finitePrior_twoPoint hx ⟨hw.1.le,hw.2.le⟩) d
    have hBv : finiteBayesValue T μ = (∫ a, finiteRisk T a f ∂μ) := rfl
    have hVs : V-c/2 < finiteBayesValue T μ := by rw [←hEQ]; exact hBayesT
    have hDiff : (∑ t ∈ Finset.Icc 1 T, E t)/(T:ℝ) =
        (∫ a, finiteRisk T a d ∂μ) - finiteBayesValue T μ := by
      rw [hBv,expected_finiteRisk_twoPoint_dates ⟨hw.1.le,hw.2.le⟩,
        expected_finiteRisk_twoPoint_dates ⟨hw.1.le,hw.2.le⟩]
      dsimp only [E]
      rw [Finset.sum_sub_distrib,sub_div]
    rw [hDiff] at hAll
    exact (show V+c/2 ≤ (∫ a, finiteRisk T a d ∂μ) by linarith only [hAll,hVs]).trans hRisk
  have hBound : ∀ᶠ T : ℕ in atTop, repeatTerminalWorstCase d T ≤ 1 := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with T hT
    apply csSup_le
    · exact ⟨_,0,by simp,rfl⟩
    rintro _ ⟨x,hx,rfl⟩
    let d' (t k : ℕ) := if 0 < t then d t k else 0
    have hAd : CountForecastAdmissible d' := by
      intro t k
      by_cases ht : 0 < t
      · simpa only [d',if_pos ht] using (hd t ht).1 k
      · norm_num [d',ht]
    have hE : finiteRisk T x d = finiteRisk T x d' := by
      unfold finiteRisk
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      have H : 0 < t := (Finset.mem_Icc.mp ht).1
      simp [d',H]
    change finiteRisk T x d ≤ 1
    rw [hE]
    exact finiteRisk_le_one hT hx hAd
  have hCob : atTop.IsCoboundedUnder (· ≥ ·) (repeatTerminalWorstCase d) :=
    isCoboundedUnder_ge_of_eventually_le atTop hBound
  exact (show V < V+c/2 by linarith).trans_le (le_liminf_of_le hCob hGap)

#print axioms repeatedTerminal_strict_liminf_of_twoPoint_saddle
end
end MathProofs.SequentialRobustLearning
