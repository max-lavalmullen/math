import MathProofs.SequentialUnscalePrior

/-! A positive band in the interior ensures all count marginals are positive.
Every optimal prior then has the common minimax report and its own contacts
are uniformly bounded in the original scaled strength coordinate. -/
open scoped Topology
open Filter Set MeasureTheory
open MathProofs.SequentialFiniteSaddle
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem interior_band_pos_count_mass {T : ℕ} {ℓ L : ℝ} {μ : Measure ℝ}
    (hT : 0 < T) (hμ : FinitePrior μ) (hℓ : 0 ≤ ℓ) (hL : L < Real.sqrt (T:ℝ))
    (hm : 0 < μ.real (finiteScaledBandSet T ℓ L)) (j : CountIndex T) :
    0 < mass (priorMoments T μ) j := by
  letI := hμ.1
  have hs : 0 < Real.sqrt (T:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hT)
  have hS : 0 < μ (finiteScaledBandSet T ℓ L) :=
    pos_iff_ne_zero.mpr (fun h ↦ (ne_of_gt hm) (by simp [measureReal_def,h]))
  let q (x : ℝ) := countProbability x j.1.val j.2.val
  have hi := (countMoments_integrable T μ hμ)
  change 0 < massCLM j (∫ x, countMoments T x ∂μ)
  rw [←(massCLM j).integral_comp_comm hi]
  change 0 < ∫ x, q x ∂μ
  have hqi : Integrable q μ := (massCLM j).integrable_comp hi
  have hq₀ : 0 ≤ᵐ[μ] q := by
    filter_upwards [strength_ae μ hμ] with x hx
    exact countProbability_nonneg hx _ _
  apply (integral_pos_iff_support_of_nonneg_ae hq₀ hqi).2
  refine hS.trans_le (measure_mono fun x hx ↦ ?_)
  have hb : x*Real.sqrt (T:ℝ) ∈ Icc ℓ L := hx
  have hx₀ : 0 ≤ x := nonneg_of_mul_nonneg_left (hℓ.trans hb.1) hs
  have hx₁ : x < 1 := (mul_lt_mul_right hs).mp (by simpa using hb.2.trans_lt hL)
  have hK : j.2.val ≤ j.1.val := Nat.lt_succ_iff.mp j.2.isLt
  exact (countProbability_pos ⟨hx₀,hx₁.le⟩ hx₁ _ _ hK).ne'

theorem finite_optimal_Bayes_eq_minimax {T : ℕ} (hT : 0 < T) {μ : Measure ℝ}
    (hμ : isFiniteOptimalPrior T μ) {d : ℕ → ℕ → ℝ}
    (hd : worstCountRisk T d = finiteValue T)
    (hpos : ∀ j : CountIndex T, 0 < mass (priorMoments T μ) j) :
    ∀ t ∈ Finset.Icc 1 T, ∀ k ≤ t, d t k = finiteBayes μ t k := by
  have hE := ((finite_expected_le_worst T μ hμ.1 d).trans_eq hd).antisymm
    (hμ.2 ▸ finiteBayes_value_le_expected T μ hμ.1 d)
  rw [priorMoments_expectedRisk T μ hμ.1,←hμ.2,priorMoments_bayesValue T μ hμ.1] at hE
  have hR : (0:ℝ) < T := by exact_mod_cast hT
  have h := (risk_eq_value_iff _ _ hpos).mp ((div_left_inj' hR.ne').mp hE)
  intro t ht k hk
  let j : CountIndex T := ⟨⟨t,ht⟩,⟨k,Nat.lt_succ_iff.mpr hk⟩⟩
  exact (congrFun h j).trans (priorMoments_report _ _ hμ.1 j)

theorem eventually_finiteOptimal_prior_contacts_bounded {A ℓ₀ L₀ η V : ℝ}
    (ν : ProbabilityMeasure (StrengthInterval A)) (hℓ₀ : 0 < ℓ₀) (hη : 0 < η)
    (hm : η ≤ (ν : Measure _).real (scaledStrengthBand A ℓ₀ L₀)) (hV : 0 < V)
    (hB : gaussianBayesValue (scaledGaussianPrior ν) = V)
    (hG : ∀ a ≥ 0, gaussianRisk a (gaussianBayes (scaledGaussianPrior ν)) ≤ V)
    {b : ℝ} (hb : 0 < b)
    (hs : ∀ a ≥ 0, a ≠ 0 → a ≠ b →
      gaussianRisk a (gaussianBayes (scaledGaussianPrior ν)) < V) :
    ∃ M ≥ (0:ℝ), ∀ᶠ T : ℕ in atTop, ∀ μ, isFiniteOptimalPrior T μ →
      ∀ᵐ x ∂μ, x*Real.sqrt (T:ℝ) < M := by
  let ℓ := b/2
  let L := b+1
  have hℓ : 0 < ℓ := by dsimp [ℓ]; linarith
  have hℓb : ℓ < b := by dsimp [ℓ]; linarith
  have hbL : b < L := by dsimp [L]; linarith
  have hBand := eventually_finiteOptimal_prior_positive_band ν hℓ₀ hη hm hV hB hG hℓ hℓb hbL hs
  have hValue := fixedCompactPrior_value_eventually_below_minimax ν (v := V/2) (by rw [hB]; linarith)
  obtain ⟨M,hM,H⟩ := finiteRisk_contact_localization (L := L) hℓ
    (show 0 < V/8 by linarith) (show 0 < V/2 by linarith)
  refine ⟨M,hM,?_⟩
  filter_upwards [hBand,hValue,eventually_gt_atTop (0:ℕ),
    eventually_ge_atTop (⌈2*L^2+1⌉₊)] with T hband hval hT hlarge μ hμ
  have hR := (Nat.le_ceil (2*L^2+1)).trans (show (⌈2*L^2+1⌉₊:ℝ) ≤ T from by exact_mod_cast hlarge)
  have hsquare : L^2 < (T:ℝ) := by linarith only [hR,sq_nonneg L]
  have hLT : L < Real.sqrt (T:ℝ) := (le_abs_self L).trans_lt
    (by rw [←Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hsquare)
  obtain ⟨μ₀,d,hμ₀,hD,_,hd,_⟩ := finite_minimax_attained_unique T hT
  have hpos j := interior_band_pos_count_mass hT hμ.1 hℓ.le hLT
    ((show 0 < V/8 by linarith).trans_le (hband μ hμ)) j
  have he := finite_optimal_Bayes_eq_minimax hT hμ hd hpos
  let P := latentFinitePrior T μ hμ.1
  have hM' : V/8 ≤ (P : Measure (StrengthInterval (Real.sqrt (T:ℝ)))).real (scaledStrengthBand _ ℓ L) := by
    rw [latentFinitePrior_band]; exact hband μ hμ
  have hEq : ∀ t ∈ Finset.Icc 1 T, ∀ k ≤ t, d t k = finiteBayes (scaledFinitePrior T P) t k := by
    rw [scaledFinitePrior_latent T hT]; exact he
  filter_upwards [finite_optimal_prior_on_contacts T μ hμ.1 hμ.2 d hd] with x hx
  have hS : 0 < Real.sqrt (T:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hT)
  by_contra! h
  have ha : x*Real.sqrt (T:ℝ) ≤ Real.sqrt (T:ℝ) := by
    simpa using mul_le_mul_of_nonneg_right hx.1.2 hS.le
  have hTail := H T hT (by linarith only [hR]) P hM' d hD hEq _ h ha
  have hAcc : localAccuracy T (x*Real.sqrt (T:ℝ)) = x := mul_div_cancel_right₀ _ hS.ne'
  rw [hAcc,hx.2] at hTail
  exact (not_lt_of_ge hval.le) hTail

#print axioms eventually_finiteOptimal_prior_contacts_bounded
end
end MathProofs.SequentialRobustLearning
