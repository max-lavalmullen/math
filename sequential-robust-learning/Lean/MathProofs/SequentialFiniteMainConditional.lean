import MathProofs.SequentialUniformFiniteTwoAtom
import MathProofs.SequentialTwoAtomMomentLimit

/-! The entire finite-horizon two-atom assertion and parameter limits
follow from the independently certified limiting saddle and strict shape. -/
open scoped Topology
open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1800000

theorem finite_twoAtom_and_tendsto_of_gaussian_shape {A ℓ L η V b w s l r R D m₁ m₂ : ℝ}
    (ν : ProbabilityMeasure (StrengthInterval A)) (hℓ : 0 < ℓ) (hη : 0 < η)
    (hm : η ≤ (ν : Measure _).real (scaledStrengthBand A ℓ L)) (hV : 0 < V)
    (hB : gaussianBayesValue (scaledGaussianPrior ν) = V)
    (hG : ∀ a ≥ 0, gaussianRisk a (gaussianBayes (scaledGaussianPrior ν)) ≤ V)
    (hStrict : ∀ a ≥ 0, a ≠ 0 → a ≠ b → gaussianRisk a (gaussianBayes (scaledGaussianPrior ν)) < V)
    (hUnique : ∀ μ : Measure ℝ, Prior μ → gaussianBayesValue μ = V → μ = scaledGaussianPrior ν)
    (hRep : scaledGaussianPrior ν = twoPointPrior b w) (hw : w ∈ Ioo 0 1)
    (hs : 0 < s) (hsD : s < D) (hl : 0 < l) (hb : b ∈ Ioo l r) (hr : r < R)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (g₁ g₂ : ℝ → ℝ)
    (hg₁ : ∀ t ∈ Icc 0 D ∪ Icc l R,
      HasDerivAt (fun x ↦ gaussianRisk x (gaussianBayes (scaledGaussianPrior ν))) (g₁ t) t)
    (hg₂ : ∀ t ∈ Icc l R, HasDerivAt g₁ (g₂ t) t)
    (hS : ∀ t ∈ Icc 0 D, g₁ t ≤ -m₁) (hC : ∀ t ∈ Icc l R, g₂ t ≤ -m₂) :
    ∃ B W : ℕ → ℝ, Tendsto B atTop (𝓝 b) ∧ Tendsto W atTop (𝓝 w) ∧
      ∀ᶠ T : ℕ in atTop, 0 < B T ∧ B T ≤ Real.sqrt T ∧ 0 < W T ∧ W T < 1 ∧
        ∀ μ, isFiniteOptimalPrior T μ ↔ μ = twoPointPrior (B T / Real.sqrt T) (W T) := by
  classical
  have hb₀ : 0 < b := hl.trans hb.1
  have hTwo := eventual_unique_twoAtom_of_all_support hl
    (eventual_all_finiteOptimal_twoAtom ν hℓ hη hm hV hB hG hStrict hUnique hs hsD hl hb hr hm₁ hm₂
      g₁ g₂ hg₁ hg₂ hS hC)
  obtain ⟨M,hM,hBound⟩ :=
    eventually_finiteOptimal_prior_contacts_bounded ν hℓ hη hm hV hB hG hb₀ hStrict
  let N := max M (max A b)
  have hMN : M ≤ N := le_max_left _ _
  have hAN : A ≤ N := (le_max_left A b).trans (le_max_right M _)
  have hbN : b ≤ N := (le_max_right A b).trans (le_max_right M _)
  let q₀ := widenPrior hAN ν
  have hq₀ : scaledGaussianPrior q₀ = scaledGaussianPrior ν := scaledGaussianPrior_widenPrior hAN ν
  have hLarge : ∀ᶠ T : ℕ in atTop, r ≤ Real.sqrt (T:ℝ) := by
    filter_upwards [eventually_ge_atTop (⌈r^2+1⌉₊)] with T hT
    have ht : (r^2+1:ℝ) ≤ T := (Nat.le_ceil _).trans (by exact_mod_cast hT)
    have hh : |r| ≤ Real.sqrt (T:ℝ) := by
      rw [←Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith only [ht])
    exact (le_abs_self r).trans hh
  have hE : ∀ᶠ T : ℕ in atTop, ∃ a ∈ Icc l r, ∃ v ∈ Ioo 0 1,
      ∃ q : ProbabilityMeasure (StrengthInterval N), scaledFinitePrior T q = twoPointPrior (localAccuracy T a) v ∧
        r ≤ Real.sqrt T ∧ ∀ μ, isFiniteOptimalPrior T μ ↔ μ = twoPointPrior (localAccuracy T a) v := by
    filter_upwards [hTwo,hBound,hLarge,eventually_gt_atTop (0:ℕ)] with T hT hbd hL hPos
    obtain ⟨a,ha,v,hv,hh⟩ := hT
    let μ := twoPointPrior (localAccuracy T a) v
    have hOpt : isFiniteOptimalPrior T μ := (hh μ).2 rfl
    let q := compactLatentPrior T N (hM.trans hMN) μ hOpt.1
    have hq : scaledFinitePrior T q = μ :=
      scaledFinitePrior_compactLatent T hPos (hM.trans hMN) hOpt.1
        ((hbd μ hOpt).mono fun _ ha ↦ ha.le.trans hMN)
    exact ⟨a,ha,v,hv,q,hq,hL,hh⟩
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp hE
  let P (T : ℕ) (a v : ℝ) (q : ProbabilityMeasure (StrengthInterval N)) : Prop :=
    T₀ ≤ T → a ∈ Icc l r ∧ v ∈ Ioo 0 1 ∧
      scaledFinitePrior T q = twoPointPrior (localAccuracy T a) v ∧
      r ≤ Real.sqrt T ∧ ∀ μ, isFiniteOptimalPrior T μ ↔ μ = twoPointPrior (localAccuracy T a) v
  have hPick (T : ℕ) : ∃ a v q, P T a v q := by
    by_cases hT : T₀ ≤ T
    · obtain ⟨a,ha,v,hv,q,hq,hr,hh⟩ := hT₀ T hT
      exact ⟨a,v,q,fun _ ↦ ⟨ha,hv,hq,hr,hh⟩⟩
    · exact ⟨b,w,q₀,fun h ↦ (hT h).elim⟩
  choose a v q hP using hPick
  have hOpt : ∀ᶠ T in atTop, isFiniteOptimalPrior (id T) (scaledFinitePrior (id T) (q T)) := by
    filter_upwards [eventually_ge_atTop T₀] with T hT
    rcases hP T hT with ⟨_,_,he,_,hh⟩
    exact (hh _).2 he
  have hQ := eventually_concentrated_optimal_weak_limit ν hℓ hη hm hV hB hG hStrict hb₀ hbN q₀
    (fun q hq ↦ by rw [hq₀]; exact hUnique _ (scaledGaussianPrior_isPrior q) hq)
    strictMono_id q hOpt
  have hPar := finite_twoAtom_parameters_of_weak_limit hQ hb₀ hw (a := a) (v := v)
    (by
      filter_upwards [eventually_ge_atTop T₀] with T hT
      rcases hP T hT with ⟨_,hv,he,_,_⟩
      exact ⟨⟨hv.1.le,hv.2.le⟩,he⟩) (hq₀.trans hRep)
  refine ⟨a,v,hPar.1,hPar.2,?_⟩
  filter_upwards [eventually_ge_atTop T₀] with T hT
  rcases hP T hT with ⟨ha,hv,_,hr,hAll⟩
  exact ⟨hl.trans_le ha.1,ha.2.trans hr,hv.1,hv.2,hAll⟩

#print axioms finite_twoAtom_and_tendsto_of_gaussian_shape
end
end MathProofs.SequentialRobustLearning
