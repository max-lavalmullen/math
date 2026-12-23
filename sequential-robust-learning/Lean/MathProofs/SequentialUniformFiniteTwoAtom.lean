import MathProofs.SequentialFiniteSupportAssembly

/-! The finite two-contact support and uniqueness are uniform over every
optimal prior, not merely over one convergent choice of finite optimizers. -/
open scoped Topology
open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1600000

theorem scaledGaussianPrior_widenPrior {A B : ℝ} (h : A ≤ B)
    (ν : ProbabilityMeasure (StrengthInterval A)) :
    scaledGaussianPrior (widenPrior h ν) = scaledGaussianPrior ν := by
  unfold scaledGaussianPrior
  rw [widenPrior,ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_subtype_coe (measurable_widenStrength h)]
  rfl

theorem scaledGaussianPrior_isPrior {A : ℝ} (q : ProbabilityMeasure (StrengthInterval A)) :
    Prior (scaledGaussianPrior q) := by
  constructor
  · rw [show scaledGaussianPrior q = (q.map measurable_subtype_coe.aemeasurable : Measure ℝ)
          from (ProbabilityMeasure.toMeasure_map _ _).symm]
    infer_instance
  · rw [scaledGaussianPrior,Measure.map_apply measurable_subtype_coe measurableSet_Iio]
    have hempty : (Subtype.val ⁻¹' Iio (0:ℝ) : Set (StrengthInterval A)) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx ↦ (not_lt_of_ge x.2.1) hx
    rw [hempty,measure_empty]

theorem eventual_all_finiteOptimal_twoAtom {A ℓ L η V b s l r R D m₁ m₂ : ℝ}
    (ν : ProbabilityMeasure (StrengthInterval A)) (hℓ : 0 < ℓ) (hη : 0 < η)
    (hm : η ≤ (ν : Measure _).real (scaledStrengthBand A ℓ L)) (hV : 0 < V)
    (hB : gaussianBayesValue (scaledGaussianPrior ν) = V)
    (hG : ∀ a ≥ 0, gaussianRisk a (gaussianBayes (scaledGaussianPrior ν)) ≤ V)
    (hStrict : ∀ a ≥ 0, a ≠ 0 → a ≠ b → gaussianRisk a (gaussianBayes (scaledGaussianPrior ν)) < V)
    (hUnique : ∀ μ : Measure ℝ, Prior μ → gaussianBayesValue μ = V → μ = scaledGaussianPrior ν)
    (hs : 0 < s) (hsD : s < D) (hl : 0 < l) (hb : b ∈ Ioo l r) (hr : r < R)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (g₁ g₂ : ℝ → ℝ)
    (hg₁ : ∀ t ∈ Icc 0 D ∪ Icc l R,
      HasDerivAt (fun x ↦ gaussianRisk x (gaussianBayes (scaledGaussianPrior ν))) (g₁ t) t)
    (hg₂ : ∀ t ∈ Icc l R, HasDerivAt g₁ (g₂ t) t)
    (hS : ∀ t ∈ Icc 0 D, g₁ t ≤ -m₁) (hC : ∀ t ∈ Icc l R, g₂ t ≤ -m₂) :
    ∀ᶠ T : ℕ in atTop, ∀ μ, isFiniteOptimalPrior T μ →
      (∃ a ∈ Icc l r, ∃ w ∈ Ioo 0 1, μ = twoPointPrior (localAccuracy T a) w) ∧
      worstCountRisk T (finiteBayes μ) = finiteValue T ∧
      StrictConcaveOn ℝ (Icc l r) (fun x ↦ finiteRisk T (localAccuracy T x) (finiteBayes μ)) := by
  have hb₀ : 0 < b := hl.trans hb.1
  obtain ⟨M,hM,hBound⟩ :=
    eventually_finiteOptimal_prior_contacts_bounded ν hℓ hη hm hV hB hG hb₀ hStrict
  let N := max M (max A b)
  have hMN : M ≤ N := le_max_left _ _
  have hAN : A ≤ N := (le_max_left A b).trans (le_max_right M _)
  have hbN : b ≤ N := (le_max_right A b).trans (le_max_right M _)
  let q₀ := widenPrior hAN ν
  have hq₀ : scaledGaussianPrior q₀ = scaledGaussianPrior ν := scaledGaussianPrior_widenPrior hAN ν
  have hVlim := finiteValue_tendsto_of_compact_gaussian_saddle ν hℓ hη hm hV hB hG
  by_contra hfail
  have H := (not_eventually.mp hfail).and_eventually
    (hBound.and (eventually_gt_atTop (0:ℕ)))
  obtain ⟨i,hi,hbad⟩ := extraction_of_frequently_atTop H
  have hPick (n : ℕ) : ∃ μ, isFiniteOptimalPrior (i n) μ ∧
      (∀ᵐ x ∂μ, x*Real.sqrt ((i n):ℝ) ≤ N) ∧
      ¬ ((∃ a ∈ Icc l r, ∃ w ∈ Ioo 0 1, μ = twoPointPrior (localAccuracy (i n) a) w) ∧
        worstCountRisk (i n) (finiteBayes μ) = finiteValue (i n) ∧
        StrictConcaveOn ℝ (Icc l r) (fun x ↦ finiteRisk (i n) (localAccuracy (i n) x) (finiteBayes μ))) := by
    rcases hbad n with ⟨hn,hbound,ht⟩
    push_neg at hn
    obtain ⟨μ,hμ,hNo⟩ := hn
    exact ⟨μ,hμ,((hbound μ hμ).mono fun _ hx ↦ hx.le.trans hMN),fun H ↦ hNo H.1 H.2.1 H.2.2⟩
  choose μ hOpt hSup hNo using hPick
  let q (n : ℕ) := compactLatentPrior (i n) N (hM.trans hMN) (μ n) (hOpt n).1
  have hRep (n : ℕ) : scaledFinitePrior (i n) (q n) = μ n :=
    scaledFinitePrior_compactLatent _ (hbad n).2.2 (hM.trans hMN) (hOpt n).1 (hSup n)
  have hOpt' : ∀ᶠ n in atTop, isFiniteOptimalPrior (i n) (scaledFinitePrior (i n) (q n)) :=
    Eventually.of_forall fun n ↦ hRep n ▸ hOpt n
  have hUni (q : ProbabilityMeasure (StrengthInterval N))
      (h : gaussianBayesValue (scaledGaussianPrior q) = V) :
      scaledGaussianPrior q = scaledGaussianPrior q₀ := by
    rw [hq₀]
    exact hUnique _ (scaledGaussianPrior_isPrior q) h
  have hQ := eventually_concentrated_optimal_weak_limit ν hℓ hη hm hV hB hG hStrict hb₀ hbN
    q₀ hUni hi q hOpt'
  obtain ⟨p,hp,he,_⟩ := exists_tendsto_extension hi hQ
  have hCheck := eventual_movingOptimal_is_twoAtom hp hVlim hV hs hsD hl hb hr hm₁ hm₂
    (fun a ha ↦ by rw [hq₀]; exact hStrict a ha.1) g₁ g₂
    (by simpa only [hq₀] using hg₁) hg₂ hS hC
  obtain ⟨n,hn⟩ := (hi.tendsto_atTop.eventually hCheck).exists
  have hn' := hn (by rw [he n,hRep]; exact hOpt n)
  rw [he n,hRep] at hn'
  exact hNo n hn'

theorem eventual_unique_twoAtom_of_all_support {l r : ℝ} (hl : 0 < l)
    (h : ∀ᶠ T : ℕ in atTop, ∀ μ, isFiniteOptimalPrior T μ →
      (∃ a ∈ Icc l r, ∃ w ∈ Ioo 0 1, μ = twoPointPrior (localAccuracy T a) w) ∧
      worstCountRisk T (finiteBayes μ) = finiteValue T ∧
      StrictConcaveOn ℝ (Icc l r) (fun x ↦ finiteRisk T (localAccuracy T x) (finiteBayes μ))) :
    ∀ᶠ T : ℕ in atTop, ∃ a ∈ Icc l r, ∃ w ∈ Ioo 0 1,
      ∀ μ, isFiniteOptimalPrior T μ ↔ μ = twoPointPrior (localAccuracy T a) w := by
  have hLarge : ∀ᶠ T : ℕ in atTop, r ≤ Real.sqrt (T:ℝ) := by
    filter_upwards [eventually_ge_atTop (⌈r^2+1⌉₊)] with T hT
    have ht : (r^2+1:ℝ) ≤ T := (Nat.le_ceil _).trans (by exact_mod_cast hT)
    have hh : |r| ≤ Real.sqrt (T:ℝ) := by
      rw [←Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith only [ht])
    exact (le_abs_self r).trans hh
  filter_upwards [h,hLarge,eventually_gt_atTop (0:ℕ)] with T hT hr hPos
  obtain ⟨μ₀,d₀,hμ₀,_,hV,_,_⟩ := finite_minimax_attained_unique T hPos
  have hOpt : isFiniteOptimalPrior T μ₀ := ⟨hμ₀,hV⟩
  obtain ⟨⟨a,ha,w,hw,he⟩,hD,hC⟩ := hT μ₀ hOpt
  refine ⟨a,ha,w,hw,fun μ ↦ ⟨?_,fun hh ↦ hh.trans he.symm ▸ hOpt⟩⟩
  intro hμ
  obtain ⟨⟨c,hc,v,hv,hq⟩,_,_⟩ := hT μ hμ
  have hs : 0 < Real.sqrt (T:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hPos)
  have hp (x : ℝ) (hx : x ∈ Icc l r) : 0 < localAccuracy T x := div_pos (hl.trans_le hx.1) hs
  have hA (x : ℝ) : localAccuracy T x * Real.sqrt (T:ℝ) = x :=
    div_mul_cancel₀ _ hs.ne'
  have h1 : isFiniteOptimalPrior T (twoPointPrior (localAccuracy T a) w) := he ▸ hOpt
  have h2 : isFiniteOptimalPrior T (twoPointPrior (localAccuracy T c) v) := hq ▸ hμ
  have ⟨hab,hwv⟩ := finite_twoAtom_eq_of_strict_contact hPos hD (hp a ha).ne' (hp c hc).ne' hw hv
    (by rwa [hA]) (by rwa [hA]) hr hl.le hC h1 h2
  rw [hq,←hab,←hwv]

#print axioms eventual_all_finiteOptimal_twoAtom
#print axioms eventual_unique_twoAtom_of_all_support
end
end MathProofs.SequentialRobustLearning
