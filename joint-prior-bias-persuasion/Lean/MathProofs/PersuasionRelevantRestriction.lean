import MathProofs.PersuasionColumnStability
import MathProofs.PersuasionDirectSignalImplementation
import MathProofs.PersuasionWeakDirectOracle

/-! The relevant-action convention is used at the actual reachable
likelihoods: restriction preserves the weak LP, and a strictly winning
relevant recommendation is obeyed even if an irrelevant action ties. -/
namespace JointPriorBiasPersuasion
open Set MeasureTheory
open scoped BigOperators
noncomputable section

variable {I A : Type*} [Fintype I] [Fintype A]

theorem normalized_weaklyWins_iff (μ q : I → ℝ) (α : ℝ) (u : A → I → ℝ) (a : A)
    (hp : 0<columnTotal q) :
    weaklyWins μ α u a (normalizedColumn q) ↔ weaklyWins μ α u a q := by
  have h : normalizedColumn q=(columnTotal q)⁻¹ • q := by
    funext i
    simp [normalizedColumn,div_eq_mul_inv,mul_comm]
  rw [h]
  unfold weaklyWins
  simp only [likelihood_score_smul,mul_le_mul_left (inv_pos.mpr hp)]

theorem weak_relevant_restriction_equivalent (μ : I → ℝ) (α : ℝ) (u : A → I → ℝ)
    (S : Finset A)
    (hcover : ∀ q∈likelihoodSimplex I, ∃ b∈S, weaklyWins μ α u b q)
    (q : I → ℝ) (hq : ∀ i, 0≤q i) (a : A) (ha : a∈S) :
    (∀ b∈S, receiverLikelihoodScore μ q α u b≤receiverLikelihoodScore μ q α u a) ↔
      weaklyWins μ α u a q := by
  constructor
  · intro h
    by_cases htotal : columnTotal q=0
    · have hz : q=0 := by
        funext i
        exact le_antisymm
          ((Finset.single_le_sum (fun j _ ↦ hq j) (Finset.mem_univ i)).trans_eq htotal)
          (hq i)
      subst q
      intro b
      simp [receiverLikelihoodScore]
    · have hp : 0<columnTotal q := lt_of_le_of_ne (columnTotal_nonneg hq) (Ne.symm htotal)
      obtain ⟨b,hb,hbest⟩ := hcover (normalizedColumn q) (normalizedColumn_mem hq hp)
      have hb' := (normalized_weaklyWins_iff μ q α u b hp).1 hbest
      exact fun c ↦ (hb' c).trans (h b hb)
  · exact fun h b _ ↦ h b

theorem strict_relevant_winner_is_selected (μ : I → ℝ) (α : ℝ) (u : A → I → ℝ)
    (S : Finset A) (q : I → ℝ) (a b : A)
    (hb : b∈S) (hbest : weaklyWins μ α u b q)
    (hstrict : ∀ c∈S, c≠a → receiverLikelihoodScore μ q α u c <
      receiverLikelihoodScore μ q α u a) :
    b=a := by
  by_contra H
  exact (not_lt_of_ge (hbest a)) (hstrict b hb H)

theorem weak_oracle_value_approached_by_actual_finite_signals [Nonempty I]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : I → ℝ) (α : ℝ) (u s : A → I → ℝ) {y : A → I → ℝ} (hy : y∈strictDirectSet μ α u) :
    ∃ x∈weakDirectSet μ α u,
      (∀ w∈weakDirectSet μ α u, directSenderObjective μ s w≤directSenderObjective μ s x) ∧
      ∀ ε>0, ∃ z : A → I → ℝ,
        (∀ i, IsProbabilityMeasure (directRecommendationLaw z i)) ∧
        (∀ a, strictlyWins μ α u a (signalDensities (directRecommendationLaw z) a)) ∧
        |(∑ i, μ i*(∫ a,s a i ∂directRecommendationLaw z i))-directSenderObjective μ s x|<ε := by
  obtain ⟨x,hx,hmax,_⟩ := weak_direct_optimum_is_strict_supremum μ α u s hy
  refine ⟨x,hx,hmax,fun ε hε ↦ ?_⟩
  obtain ⟨z,hz,hclose⟩ := strict_direct_near_weak μ α u s hx hy ε hε
  obtain ⟨hgood,hpay⟩ := strict_direct_recommendations_genuinely_implemented z hz.1 hz.2.1 μ α u s hz.2.2
  refine ⟨z,directRecommendationLaw_probability z hz.1,hgood,?_⟩
  rw [hpay]
  exact hclose

#print axioms weak_relevant_restriction_equivalent
#print axioms strict_relevant_winner_is_selected
#print axioms weak_oracle_value_approached_by_actual_finite_signals

end
end JointPriorBiasPersuasion
