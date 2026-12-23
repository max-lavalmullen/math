import MathProofs.PersuasionTemplateBudget

/-! The passing-prefix query-count certificate implies the published
logarithmic expected exploration bound under fresh-state sampling. -/
namespace JointPriorBiasPersuasion
open Set QueryPlan
noncomputable section

theorem log_twice_succ_le_twice_log_twice (T : ℕ) (hT : 1≤T) :
    Real.log (2*((T+1:ℕ):ℝ))≤2*Real.log (2*(T:ℝ)) := by
  have h : (1:ℝ)≤(T:ℝ) := by exact_mod_cast hT
  have hp : 0 < 2*((T+1:ℕ):ℝ) := by positivity
  have he : 2*((T+1:ℕ):ℝ) ≤ (2*(T:ℝ))^2 := by
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (by positivity : 0≤(T:ℝ))]
  have hm := Real.log_le_log hp he
  simpa only [Real.log_pow,Nat.cast_ofNat] using hm

theorem fixed_shape_expected_exploration_logarithmic {I Y R : Type*} [Fintype I]
    (μ : I → ℝ) (label : NormalizedProbe I → Y) (η : ℝ)
    (hη : 0 < η) (hμ : ∀ i, η ≤ μ i) (hμ1 : ∑ i, μ i=1)
    (dummy : NormalizedProbe I)
    (initial suffix : List (CertificateTrial (NormalizedProbe I) Y R))
    (hpasses : (eval label (scanTemplates dummy initial)).isSome)
    (T d A B : ℕ) (hT : 1≤T) (hc : trialListBudget initial ≤ A+B*horizonBisectionQueries d T) :
    expectedNormalizedProbeRounds μ label T (scanTemplates dummy (initial++suffix)) ≤
      (((A:ℝ)+2*(B:ℝ)*((d:ℝ)+3))/(Real.log 2*η)) * Real.log (2*(T:ℝ)) := by
  let mass : NormalizedProbe I → ℝ := fun q ↦ signalMass μ q.val
  have hm (q : NormalizedProbe I) : mass q ∈ Icc η 1 := by
    refine ⟨likelihood_probe_mass_bound q.val μ q.property.1 q.property.2 hμ,?_⟩
    dsimp only [mass,signalMass]
    rw [← hμ1]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_of_le_one_right (hη.le.trans (hμ i)) (likelihood_probe_mem_unit q.property i).2
  have H := scanTemplates_expected_rounds_le_prefix dummy mass label η hη hm initial suffix hpasses T
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let L := Real.log (2*(T:ℝ))
  have hlog : Real.log 2 ≤ L := by
    apply Real.log_le_log (by norm_num)
    have ht : (1:ℝ)≤(T:ℝ) := by exact_mod_cast hT
    linarith
  have hK : (horizonBisectionQueries d T:ℝ)≤((d:ℝ)+3)*(2*L/Real.log 2) :=
    (horizonBisection_logarithmic d T).trans
      (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (log_twice_succ_le_twice_log_twice T hT) log2.le)
        (by positivity))
  have c : (trialListBudget initial:ℝ) ≤ (A:ℝ)+(B:ℝ)*(horizonBisectionQueries d T:ℝ) := by
    exact_mod_cast hc
  change expectedProbeRounds mass label T (scanTemplates dummy (initial++suffix)) ≤ _
  calc
    _ ≤ (trialListBudget initial:ℝ)/η := H
    _ ≤ ((A:ℝ)+(B:ℝ)*(((d:ℝ)+3)*(2*L/Real.log 2)))/η :=
      div_le_div_of_nonneg_right
        (c.trans (add_le_add_left (mul_le_mul_of_nonneg_left hK (by positivity)) _)) hη.le
    _ ≤ (((A:ℝ)+2*(B:ℝ)*((d:ℝ)+3))/(Real.log 2*η))*L := by
      have hA := mul_le_mul_of_nonneg_left hlog (show (0:ℝ)≤(A:ℝ) by positivity)
      have hpos : 0 < Real.log 2*η := mul_pos log2 hη
      calc
        _ = ((A:ℝ)*Real.log 2 + 2*(B:ℝ)*((d:ℝ)+3)*L)/(Real.log 2*η) := by
          field_simp [log2.ne',hη.ne'] <;> ring
        _ ≤ (((A:ℝ)+2*(B:ℝ)*((d:ℝ)+3))*L)/(Real.log 2*η) := by
          apply div_le_div_of_nonneg_right _ hpos.le
          nlinarith only [hA]
        _ = _ := by ring

#print axioms fixed_shape_expected_exploration_logarithmic

end
end JointPriorBiasPersuasion
