import MathProofs.SequentialFiniteTwoAtomSupport
import MathProofs.SequentialAllOptimalWeakLimit
import MathProofs.SequentialCompactBayesContactShape

/-! Assemble finite support on the two contacts from the strict Gaussian
saddle hypotheses. No numerical sign hypothesis is discharged here. -/
open scoped Topology
open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1800000

theorem scaledFinitePrior_ae_scaledBand {M : ℝ} {T : ℕ} (hT : 0 < T)
    (q : ProbabilityMeasure (StrengthInterval M)) :
    ∀ᵐ x ∂scaledFinitePrior T q, x*Real.sqrt (T:ℝ) ∈ Icc 0 M := by
  have ht : Real.sqrt (T:ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hT)).ne'
  have hm : Measurable (fun x : StrengthInterval M ↦ localAccuracy T (x:ℝ)) :=
    measurable_subtype_coe.div_const _
  unfold scaledFinitePrior
  refine (ae_map_iff hm.aemeasurable (p := fun x ↦ x*Real.sqrt (T:ℝ) ∈ Icc 0 M)
    (measurable_id.mul_const _ measurableSet_Icc)).2 (Eventually.of_forall fun x ↦ ?_)
  rw [localAccuracy,div_mul_cancel₀ _ ht]
  exact x.property

theorem compactOptimal_Bayes_worst_eq {M : ℝ} {T : ℕ} (hT : 0 < T)
    (hM : M < Real.sqrt (T:ℝ)) (q : ProbabilityMeasure (StrengthInterval M))
    (hopt : isFiniteOptimalPrior T (scaledFinitePrior T q)) :
    worstCountRisk T (finiteBayes (scaledFinitePrior T q)) = finiteValue T := by
  let μ := scaledFinitePrior T q
  letI : IsProbabilityMeasure μ := hopt.1.1
  have H := scaledFinitePrior_ae_scaledBand hT q
  have hBand : μ.real (finiteScaledBandSet T 0 M) = 1 := by
    have hMeas : MeasurableSet (finiteScaledBandSet T 0 M) := measurable_id.mul_const _ measurableSet_Icc
    have hP : μ (finiteScaledBandSet T 0 M) = 1 := (mem_ae_iff_prob_eq_one hMeas).mp H
    rw [Measure.real,hP,ENNReal.toReal_one]
  obtain ⟨μ₀,d,hμ₀,hD,_,hd,_⟩ := finite_minimax_attained_unique T hT
  have he := finite_optimal_Bayes_eq_minimax hT hopt hd
    (interior_band_pos_count_mass hT hopt.1 le_rfl hM (by rw [hBand]; norm_num))
  have hRisk (x : ℝ) : finiteRisk T x (finiteBayes μ) = finiteRisk T x d := by
    unfold finiteRisk
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    apply Finset.sum_congr rfl
    intro k hk
    rw [he t ht k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  change sSup ((fun x ↦ finiteRisk T x (finiteBayes μ)) '' Icc 0 1) = _
  simp_rw [hRisk]
  exact hd

theorem eventual_movingBayes_contacts_in {M V : ℝ}
    {q : ℕ → ProbabilityMeasure (StrengthInterval M)}
    {q₀ : ProbabilityMeasure (StrengthInterval M)} (hQ : Tendsto q atTop (𝓝 q₀))
    (hV : Tendsto finiteValue atTop (𝓝 V)) {U : Set ℝ} (hU : IsOpen U)
    (hs : ∀ a ∈ Icc 0 M, a ∉ U → gaussianRisk a (gaussianBayes (scaledGaussianPrior q₀)) < V) :
    ∀ᶠ T : ℕ in atTop, ∀ a ∈ Icc 0 M,
      finiteRisk T (localAccuracy T a) (finiteBayes (scaledFinitePrior T (q T))) = finiteValue T →
      a ∈ U := by
  let K := Icc (0:ℝ) M ∩ Uᶜ
  have hK : IsCompact K := isCompact_Icc.inter_right hU.isClosed_compl
  have hK₀ : K ⊆ Ici 0 := fun _ hx ↦ hx.1.1
  obtain ⟨c,hc,hcB⟩ := uniform_strict_gap_on_compact hK hK₀ q₀ (fun x hx ↦ hs x hx.1 hx.2)
  have H := eventually_finiteRisk_uniform_on_compact hQ hK hK₀ (show 0 < c/3 by positivity)
  filter_upwards [H,hV.eventually (lt_mem_nhds (show V-c/3 < V by linarith))] with T hT hv a ha he
  by_contra hna
  have hk : a ∈ K := ⟨ha,hna⟩
  have hx := (abs_lt.mp (hT a hk)).2
  linarith only [hx,hcB a hk,he,hv,hc]

theorem eventual_movingOptimal_is_twoAtom {M V b s l r R D m₁ m₂ : ℝ}
    {q : ℕ → ProbabilityMeasure (StrengthInterval M)}
    {q₀ : ProbabilityMeasure (StrengthInterval M)} (hQ : Tendsto q atTop (𝓝 q₀))
    (hV : Tendsto finiteValue atTop (𝓝 V)) (hV₀ : 0 < V) (hs : 0 < s) (hsD : s < D)
    (hl : 0 < l) (hb : b ∈ Ioo l r) (hr : r < R) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hStrict : ∀ a ∈ Icc 0 M, a ≠ 0 → a ≠ b → gaussianRisk a (gaussianBayes (scaledGaussianPrior q₀)) < V)
    (g₁ g₂ : ℝ → ℝ)
    (hg₁ : ∀ t ∈ Icc 0 D ∪ Icc l R,
      HasDerivAt (fun x ↦ gaussianRisk x (gaussianBayes (scaledGaussianPrior q₀))) (g₁ t) t)
    (hg₂ : ∀ t ∈ Icc l R, HasDerivAt g₁ (g₂ t) t)
    (hS : ∀ t ∈ Icc 0 D, g₁ t ≤ -m₁) (hC : ∀ t ∈ Icc l R, g₂ t ≤ -m₂) :
    ∀ᶠ T : ℕ in atTop, isFiniteOptimalPrior T (scaledFinitePrior T (q T)) →
      (∃ a ∈ Icc l r, ∃ w ∈ Ioo 0 1, scaledFinitePrior T (q T) = twoPointPrior (localAccuracy T a) w) ∧
      worstCountRisk T (finiteBayes (scaledFinitePrior T (q T))) = finiteValue T ∧
      StrictConcaveOn ℝ (Icc l r)
        (fun x ↦ finiteRisk T (localAccuracy T x) (finiteBayes (scaledFinitePrior T (q T)))) := by
  let U := Iio s ∪ Ioo l r
  have hU : IsOpen U := isOpen_Iio.union isOpen_Ioo
  have hLoc := eventual_movingBayes_contacts_in hQ hV hU (fun a ha hna ↦
    hStrict a ha (fun e ↦ hna (e ▸ Or.inl hs)) (fun e ↦ hna (e ▸ Or.inr hb)))
  have hAnti := eventual_compactBayes_decreasing hQ (le_refl (0:ℝ)) hsD hm₁ g₁
    (fun t ht ↦ hg₁ t (Or.inl ht)) hS
  have hConc := eventual_compactBayes_shape hQ hl.le hr hm₂ g₁ g₂
    (fun t ht ↦ hg₁ t (Or.inr ht)) hg₂ hC
  have hLarge : ∀ᶠ T : ℕ in atTop, max M r < Real.sqrt (T:ℝ) := by
    let C := max M r
    filter_upwards [eventually_ge_atTop (⌈C^2+1⌉₊)] with T hT
    have ht : (C^2+1:ℝ) ≤ T := (Nat.le_ceil _).trans (by exact_mod_cast hT)
    have hAbs : |C| < Real.sqrt (T:ℝ) := by
      rw [←Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith only [ht])
    exact (le_abs_self C).trans_lt hAbs
  filter_upwards [hLarge,hLoc,hAnti,hConc,eventually_gt_atTop (0:ℕ),
    hV.eventually (lt_mem_nhds hV₀)] with T hL hLoc hAnti hConc hT hv hO
  let μ := scaledFinitePrior T (q T)
  let d := finiteBayes μ
  have hD := compactOptimal_Bayes_worst_eq hT ((le_max_left _ _).trans_lt hL) (q T) hO
  have hA := finite_optimal_prior_on_contacts T μ hO.1 hO.2 d hD
  have hX : ∀ᵐ x ∂μ, x*Real.sqrt (T:ℝ) ∈ Icc 0 s ∪ Icc l r := by
    filter_upwards [scaledFinitePrior_ae_scaledBand hT (q T),hA] with x hx hax
    have hsqrt : Real.sqrt (T:ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hT)).ne'
    have hF : localAccuracy T (x*Real.sqrt (T:ℝ)) = x := mul_div_cancel_right₀ _ hsqrt
    have hUx := hLoc _ hx (by rw [hF]; exact hax.2)
    rcases hUx with hU|hU
    · exact Or.inl ⟨hx.1,hU.le⟩
    · exact Or.inr ⟨hU.1.le,hU.2.le⟩
  exact ⟨finitePrior_twoAtom_of_localized_ae_contacts hT hO hD hv hs.le hl
    ((le_max_right _ _).trans hL.le) hAnti hConc hX,hD,hConc⟩

#print axioms scaledFinitePrior_ae_scaledBand
#print axioms compactOptimal_Bayes_worst_eq
#print axioms eventual_movingBayes_contacts_in
#print axioms eventual_movingOptimal_is_twoAtom
end
end MathProofs.SequentialRobustLearning
