import MathProofs.SequentialTwoAtomOptimalUnique

/-! Positive finite minimax value eliminates the degenerate one-atom cases.
The support theorem only needs localization of actual prior contacts. -/
open scoped Topology
open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1300000

theorem finiteBayesValue_dirac (T : ℕ) (a : ℝ) :
    finiteBayesValue T (Measure.dirac a) = 0 := by
  unfold finiteBayesValue
  rw [integral_dirac]
  unfold finiteRisk
  suffices h : (∑ t ∈ Finset.Icc 1 T, ∑ k ∈ Finset.range (t+1),
      countProbability a t k * (countOracle a t k - finiteBayes (Measure.dirac a) t k)^2) = 0 by
    rw [h,zero_div]
  apply Finset.sum_eq_zero
  intro t _
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : countProbability a t k = 0
  · rw [h,zero_mul]
  · have he : finiteBayes (Measure.dirac a) t k = countOracle a t k := by
      unfold finiteBayes
      simp only [integral_dirac]
      exact mul_div_cancel_left₀ _ h
    rw [he,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]

theorem prior_eq_dirac_of_ae {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ}
    (h : ∀ᵐ x ∂μ, x = a) : μ = Measure.dirac a := by
  have hae : ∀ᵐ x ∂μ, x ∈ ({a} : Set ℝ) := h
  have hμ : μ {a} = 1 := (mem_ae_iff_prob_eq_one (measurableSet_singleton _)).mp hae
  calc
    μ = μ.restrict {a} := (Measure.restrict_eq_self_of_ae_mem hae).symm
    _ = Measure.dirac a := by rw [Measure.restrict_singleton,hμ,one_smul]

theorem finitePrior_twoAtom_of_localized_ae_contacts {T : ℕ} (hT : 0 < T)
    {μ : Measure ℝ} (hμ : isFiniteOptimalPrior T μ) {d : ℕ → ℕ → ℝ}
    (hd : worstCountRisk T d = finiteValue T) (hV : 0 < finiteValue T)
    {s l r : ℝ} (hs : 0 ≤ s) (hl : 0 < l) (hr : r ≤ Real.sqrt (T:ℝ))
    (hAnti : StrictAntiOn (fun x ↦ finiteRisk T (localAccuracy T x) d) (Icc 0 s))
    (hConc : StrictConcaveOn ℝ (Icc l r) (fun x ↦ finiteRisk T (localAccuracy T x) d))
    (hLoc : ∀ᵐ x ∂μ, x*Real.sqrt (T:ℝ) ∈ Icc 0 s ∪ Icc l r) :
    ∃ b ∈ Icc l r, ∃ w ∈ Ioo 0 1, μ = twoPointPrior (localAccuracy T b) w := by
  letI := hμ.1.1
  let f := fun x ↦ finiteRisk T (localAccuracy T x) d
  let V := finiteValue T
  have ht : 0 < Real.sqrt (T:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hT)
  have hAcc (x : ℝ) : localAccuracy T (x*Real.sqrt (T:ℝ)) = x :=
    mul_div_cancel_right₀ _ ht.ne'
  have hR₀ : f 0 ≤ V := by
    have H := (worstCountRisk_bounds T d 0 (by simp)).trans_eq hd
    simpa [f,V,localAccuracy] using H
  have hR (x : ℝ) (hx : x ∈ Icc l r) : f x ≤ V := by
    refine (worstCountRisk_bounds T d _ ?_).trans_eq hd
    exact ⟨div_nonneg (hl.le.trans hx.1) ht.le,(div_le_one ht).mpr (hx.2.trans hr)⟩
  have hZero {x : ℝ} (hx : x ∈ Icc 0 s) (hxV : f x = V) : x = 0 := by
    by_contra hn
    have he := hAnti ⟨le_rfl,hs⟩ hx (lt_of_le_of_ne hx.1 (Ne.symm hn))
    change f x < f 0 at he
    rw [hxV] at he
    exact (not_lt_of_ge hR₀) he
  have hContact : ∀ᵐ x ∂μ, f (x*Real.sqrt (T:ℝ)) = V := by
    filter_upwards [finite_optimal_prior_on_contacts T μ hμ.1 hμ.2 d hd] with x hx
    simpa only [f,hAcc] using hx.2
  have hB : ∃ b ∈ Icc l r, f b = V := by
    by_contra! hn
    have hae : ∀ᵐ x ∂μ, x = 0 := by
      filter_upwards [hLoc,hContact] with x hx hX
      rcases hx with hx|hx
      · exact (mul_eq_zero.mp (hZero hx hX)).resolve_right ht.ne'
      · exact (hn _ hx hX).elim
    have hEq := prior_eq_dirac_of_ae hae
    have hVal := hμ.2
    rw [hEq,finiteBayesValue_dirac] at hVal
    exact hV.ne' hVal.symm
  obtain ⟨b,hb,hbV⟩ := hB
  have hPos : 0 < localAccuracy T b := div_pos (hl.trans_le hb.1) ht
  have hae : ∀ᵐ x ∂μ, x = 0 ∨ x = localAccuracy T b := by
    filter_upwards [hLoc,hContact] with x hx hX
    rcases hx with hx|hx
    · exact Or.inl ((mul_eq_zero.mp (hZero hx hX)).resolve_right ht.ne')
    · have he := unique_maximizer_on_strictConcave hConc hR hx hb hX hbV
      exact Or.inr ((hAcc x).symm.trans (congrArg (localAccuracy T) he))
  obtain ⟨w,hw,he⟩ := prior_eq_twoPointPrior_of_ae μ _ hPos.ne' hae
  refine ⟨b,hb,w,⟨?_,?_⟩,he⟩
  · by_contra! h
    have h' := hw.1.antisymm h
    rw [←h'] at he
    have hDir : μ = Measure.dirac 0 := by simpa [twoPointPrior] using he
    have hVal := hμ.2
    rw [hDir,finiteBayesValue_dirac] at hVal
    exact hV.ne' hVal.symm
  · by_contra! h
    have h' := hw.2.antisymm h
    rw [h'] at he
    have hDir : μ = Measure.dirac (localAccuracy T b) := by simpa [twoPointPrior] using he
    have hVal := hμ.2
    rw [hDir,finiteBayesValue_dirac] at hVal
    exact hV.ne' hVal.symm

#print axioms finiteBayesValue_dirac
#print axioms finitePrior_twoAtom_of_localized_ae_contacts
end
end MathProofs.SequentialRobustLearning
