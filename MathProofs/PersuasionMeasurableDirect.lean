import MathProofs.PersuasionSimplexChart
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-! Merge arbitrary measurable signals by their actual receiver labels.
The direct matrix preserves sender payoff and satisfies weak obedience,
including when individual signals have zero mass or ties. -/
namespace JointPriorBiasPersuasion
open Set MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

variable {I A X : Type*} [Fintype I] [Fintype A] [MeasurableSpace X]

def signalReference (K : I → Measure X) : Measure X := ∑ i,K i

def signalDensities (K : I → Measure X) (s : X) (i : I) : ℝ :=
  (K i).rnDeriv (signalReference K) s |>.toReal

theorem signalReference_dominates (K : I → Measure X) (i : I) : K i≤signalReference K := by
  apply Measure.le_iff'.2
  intro s
  rw [signalReference,Measure.finset_sum_apply]
  exact Finset.single_le_sum (fun j _ ↦ zero_le (K j s)) (Finset.mem_univ _)

private theorem finite_rnDeriv_sum_ae (K : I → Measure X) [∀ i, IsFiniteMeasure (K i)]
    (ν : Measure X) [IsFiniteMeasure ν] (T : Finset I) :
    (∑ i∈T,K i).rnDeriv ν =ᵐ[ν] fun x ↦ ∑ i∈T,(K i).rnDeriv ν x := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Measure.rnDeriv_zero ν
  | insert i T hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Measure.rnDeriv_add (K i) (∑ j∈T,K j) ν,ih] with x hx hy
    rw [Finset.sum_insert hi]
    exact hx.trans (congrArg (fun u ↦ (K i).rnDeriv ν x+u) hy)

theorem signalDensities_ae_likelihoodSimplex (K : I → Measure X)
    [∀ i, IsProbabilityMeasure (K i)] :
    ∀ᵐ x ∂signalReference K, signalDensities K x ∈ likelihoodSimplex I := by
  letI : IsFiniteMeasure (signalReference K) := by unfold signalReference; infer_instance
  have hsum := finite_rnDeriv_sum_ae K (signalReference K) Finset.univ
  have hf : ∀ᵐ x ∂signalReference K, ∀ i, (K i).rnDeriv (signalReference K) x≠∞ := by
    rw [ae_all_iff]
    exact fun i ↦ (Measure.rnDeriv_lt_top (K i) (signalReference K)).mono fun x hx ↦ hx.ne
  filter_upwards [hsum,Measure.rnDeriv_self (signalReference K),hf] with x hS hSelf hF
  refine ⟨fun _ ↦ ENNReal.toReal_nonneg,?_⟩
  change (signalReference K).rnDeriv (signalReference K) x = ∑ i,(K i).rnDeriv (signalReference K) x at hS
  rw [hSelf] at hS
  have ht := congrArg ENNReal.toReal hS.symm
  rwa [ENNReal.toReal_sum (fun i _ ↦ hF i),ENNReal.toReal_one] at ht

theorem signalDensities_actual_posterior_scores (K : I → Measure X)
    [∀ i, IsProbabilityMeasure (K i)] (μ : I → ℝ) (η α : ℝ) (hη : 0<η)
    (hμ : ∀ i, η≤μ i) (u : A → I → ℝ) :
    ∀ᵐ x ∂signalReference K, 0<signalMass μ (signalDensities K x) ∧
      ∀ a b, receiverLikelihoodScore μ (signalDensities K x) α u a ≤
          receiverLikelihoodScore μ (signalDensities K x) α u b ↔
        (∑ i,effectivePosterior μ (signalDensities K x) α i*u a i) ≤
          ∑ i,effectivePosterior μ (signalDensities K x) α i*u b i := by
  filter_upwards [signalDensities_ae_likelihoodSimplex K] with x hx
  have h := hη.trans_le (likelihood_probe_mass_bound (signalDensities K x) μ hx.1 hx.2 hμ)
  exact ⟨h,fun a b ↦ likelihood_comparison_iff μ (signalDensities K x) α u a b h⟩

def aggregatedSignals (K : I → Measure X) (act : X → A) (a : A) (i : I) : ℝ :=
  (K i).real {x | act x=a}

theorem aggregatedSignals_directRows (K : I → Measure X) [∀ i, IsProbabilityMeasure (K i)]
    (act : X → A) (hM : ∀ a, MeasurableSet {x | act x=a}) :
    DirectRows (aggregatedSignals K act) := by
  classical
  refine ⟨fun _ _ ↦ ENNReal.toReal_nonneg,fun i ↦ ?_⟩
  let C := fun a ↦ {x | act x=a}
  have disj : Set.Pairwise (↑(Finset.univ : Finset A) : Set A) (fun a b ↦ AEDisjoint (K i) (C a) (C b)) := by
    intro a _ b _ hab
    apply Disjoint.aedisjoint
    rw [Set.disjoint_left]
    intro x ha hb
    exact hab (ha.symm.trans hb)
  have hcov : (⋃ a∈(Finset.univ : Finset A),C a) = univ := by
    ext x
    simp only [mem_iUnion,Finset.mem_univ,true_and,mem_univ,iff_true]
    exact ⟨act x,trivial,rfl⟩
  have h := measure_biUnion_finset₀ (μ:=K i) disj (fun a _ ↦ (hM a).nullMeasurableSet)
  rw [hcov,measure_univ] at h
  have H := congrArg ENNReal.toReal h.symm
  rwa [ENNReal.toReal_sum (fun a _ ↦ measure_ne_top _ _),ENNReal.toReal_one] at H

theorem receiverScore_aggregate_eq_integral (K : I → Measure X) [∀ i, IsProbabilityMeasure (K i)]
    (act : X → A) (μ : I → ℝ) (α : ℝ) (u : A → I → ℝ) (a b : A) :
    receiverLikelihoodScore μ (aggregatedSignals K act a) α u b =
      ∫ x in {x | act x=a}, receiverLikelihoodScore μ (signalDensities K x) α u b ∂signalReference K := by
  letI : IsFiniteMeasure (signalReference K) := by unfold signalReference; infer_instance
  let F := fun i x ↦ likelihoodWeights μ α u b i * signalDensities K x i
  have hi (i : I) : Integrable (F i) (signalReference K) := by
    exact (Measure.integrable_toReal_rnDeriv (μ:=K i) (ν:=signalReference K)).const_mul _
  simp_rw [likelihoodScore_eq_weighted_sum]
  change (∑ i,likelihoodWeights μ α u b i*(K i).real {x | act x=a}) =
    ∫ x in {x | act x=a}, ∑ i, F i x ∂signalReference K
  rw [integral_finset_sum _ (fun i _ ↦ (hi i).integrableOn)]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [F,signalDensities]
  rw [integral_const_mul,Measure.setIntegral_toReal_rnDeriv
    (signalReference_dominates K i).absolutelyContinuous]

theorem aggregatedSignals_weakly_obedient (K : I → Measure X) [∀ i, IsProbabilityMeasure (K i)]
    (act : X → A) (hM : ∀ a, MeasurableSet {x | act x=a})
    (μ : I → ℝ) (α : ℝ) (u : A → I → ℝ)
    (hbest : ∀ᵐ x ∂signalReference K, weaklyWins μ α u (act x) (signalDensities K x)) :
    ∀ a, weaklyWins μ α u a (aggregatedSignals K act a) := by
  letI : IsFiniteMeasure (signalReference K) := by unfold signalReference; infer_instance
  intro a b
  rw [receiverScore_aggregate_eq_integral,receiverScore_aggregate_eq_integral]
  have hi (j : A) : Integrable (fun x ↦ receiverLikelihoodScore μ (signalDensities K x) α u j) (signalReference K) := by
    simp_rw [likelihoodScore_eq_weighted_sum]
    apply integrable_finset_sum _
    intro i _
    exact (Measure.integrable_toReal_rnDeriv (μ:=K i) (ν:=signalReference K)).const_mul _
  apply integral_mono_ae (hi b).integrableOn (hi a).integrableOn
  change ∀ᵐ x ∂(signalReference K).restrict {x | act x=a},
    receiverLikelihoodScore μ (signalDensities K x) α u b ≤
      receiverLikelihoodScore μ (signalDensities K x) α u a
  rw [ae_restrict_iff' (hM a)]
  filter_upwards [hbest] with x hx ha
  have ha' : act x=a := ha
  rw [ha'] at hx
  exact hx b

theorem aggregatedSignals_preserves_sender_payoff (K : I → Measure X) [∀ i, IsProbabilityMeasure (K i)]
    (act : X → A) (hM : ∀ a, MeasurableSet {x | act x=a}) (μ : I → ℝ) (u : A → I → ℝ) :
    (∑ i, μ i*(∫ x,u (act x) i ∂K i)) =
      ∑ i, μ i*(∑ a,aggregatedSignals K act a i*u a i) := by
  classical
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  let F := fun (a : A) ↦ ({x | act x=a}:Set X).indicator (fun _ ↦ u a i)
  have H : (fun x ↦ u (act x) i) = fun x ↦ ∑ a,F a x := by
    funext x
    rw [Finset.sum_eq_single (act x)]
    · simp [F]
    · intro a _ ha
      simp [F,ha.symm]
    · simp
  rw [H,integral_finset_sum _ (fun a _ ↦ (integrable_const _).indicator (hM a))]
  apply Finset.sum_congr rfl
  intro a _
  exact integral_indicator_const _ (hM a)

#print axioms signalDensities_ae_likelihoodSimplex
#print axioms signalDensities_actual_posterior_scores
#print axioms aggregatedSignals_directRows
#print axioms aggregatedSignals_weakly_obedient
#print axioms aggregatedSignals_preserves_sender_payoff

end
end JointPriorBiasPersuasion
