import MathProofs.PersuasionFreshStateProduct
import MathProofs.PersuasionCompactUpperProtocol
import MathProofs.PersuasionOneState
import MathProofs.PersuasionMeasurableDirect

/-! The named claims of Joint Prior/Bias Persuasion, with the relevant
actions determined on the actual reachable likelihood domain. The
public controller takes a known full alphabet, horizon, sender payoff,
and observations. The instance-dependent constants are quantified in
the proof, not passed to the policy. -/
namespace JointPriorBiasPersuasion
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

def reachableRelevantActions {I A : Type*} [Fintype I] [Fintype A] [DecidableEq A]
    (μ : I → ℝ) (α : ℝ) (u : A → I → ℝ) : Finset A := by
  classical
  exact Finset.univ.filter (fun a ↦ ∃ q∈likelihoodSimplex I,strictlyWins μ α u a q)

theorem mem_reachableRelevantActions {I A : Type*} [Fintype I] [Fintype A] [DecidableEq A]
    (μ : I → ℝ) (α : ℝ) (u : A → I → ℝ) (a : A) :
    a∈reachableRelevantActions μ α u ↔ ∃ q∈likelihoodSimplex I,strictlyWins μ α u a q := by
  simp [reachableRelevantActions]

theorem published_pointwise_logarithmic_adaptive_policy {A : Type*}
    [Fintype A] [DecidableEq A] [Encodable A] (d : ℕ) (hd : 0<d)
    (μ : Fin (d+1) → ℝ) (hμ : ∀ i,0<μ i) (hμ1 : ∑ i,μ i=1)
    (α : ℝ) (_hα : α∈Ioc (0:ℝ) 1) (u s : A → Fin (d+1) → ℝ)
    (label : NormalizedProbe (Fin (d+1)) → A) (hLabel : realizesWeakBest μ α u label)
    (hRelevant : ∀ q,label q∈reachableRelevantActions μ α u)
    (a₀ : A) (hprior : strictlyWins μ α u a₀ (fun _ ↦ 1))
    (M : ℝ) (hM : 0<M) (hs : ∀ a i,|s a i|≤M) :
    let Z := reachableRelevantActions μ α u
    ∃ o∈weakDirectSet μ α (fun a : Z ↦ u a.val),
      (∀ z∈weakDirectSet μ α (fun a : Z ↦ u a.val),
        directSenderObjective μ (fun a : Z ↦ s a.val) z≤directSenderObjective μ (fun a : Z ↦ s a.val) o) ∧
      ∃ C>0, ∀ T : ℕ, 1≤T →
        observablePolicyRegret μ label T s (extendRelevantDirect Z o)≤C*Real.log (2*(T:ℝ)) := by
  classical
  let Z := reachableRelevantActions μ α u
  let p := poolLikelihood d
  have ha₀ : a₀∈Z := by
    let a := label p
    have ha := hRelevant p
    have h : a=a₀ := by
      by_contra hne
      have hbad := hprior a hne
      have hBest := hLabel p a₀
      let marginScale : ℝ := (((d+1:ℕ):ℝ)⁻¹)
      let ones : Fin (d+1) → ℝ := fun _ ↦ 1
      have hn : 0<marginScale := by unfold marginScale; positivity
      have hp : p.val=marginScale • ones := by
        funext j
        change marginScale=marginScale*1
        simp
      change receiverLikelihoodScore μ p.val α u a₀≤receiverLikelihoodScore μ p.val α u a at hBest
      rw [hp,likelihood_score_smul,likelihood_score_smul,mul_le_mul_left hn] at hBest
      exact (not_lt_of_ge hBest) hbad
    exact h ▸ ha
  obtain ⟨η,hη,hFloor⟩ := exists_uniform_positive_floor μ hμ
  exact actual_unknown_relevant_regret_all_positive_horizons (ν:=freshStateProduct μ (fun i ↦ (hμ i).le) hμ1)
    hd μ α u s η hη hFloor hμ1 label hLabel Z hRelevant
    (fun a ha ↦ (mem_reachableRelevantActions μ α u a).mp ha) a₀ ha₀ hprior
    (fun t ω ↦ ω t) (freshStateProduct_independent μ (fun i ↦ (hμ i).le) hμ1)
    (fun t ↦ measurable_pi_apply t) (freshStateProduct_law μ (fun i ↦ (hμ i).le) hμ1)
    M hM hs

theorem published_one_state_pooling_zero_loss {A : Type*} [Fintype A]
    (μ : Fin 1 → ℝ) (hμ : ∑ i,μ i=1) (α : ℝ) (u s : A → Fin 1 → ℝ)
    (a₀ : A) (hp : strictlyWins μ α u a₀ (fun _ ↦ 1))
    (label : NormalizedProbe (Fin 1) → A) (hLabel : realizesWeakBest μ α u label)
    (x : A → Fin 1 → ℝ) (hx : x∈weakDirectSet μ α u) :
    directSenderObjective μ s x=finiteSenderStagePayoff μ label s (.pool) := by
  have hP : (poolLikelihood 0).val=fun _ ↦ (1:ℝ) := by
    funext i
    norm_num [poolLikelihood]
  have hlabel : label (poolLikelihood 0)=a₀ := by
    by_contra H
    have hw := hp (label (poolLikelihood 0)) H
    have hb := hLabel (poolLikelihood 0) a₀
    rw [hP] at hb
    exact (not_lt_of_ge hb) hw
  rw [one_state_oracle_payoff_constant μ hμ α u s a₀ hp hx]
  have hμ0 : μ 0=1 := by simpa using hμ
  simp [finiteSenderStagePayoff,hlabel,Fin.sum_univ_one,hμ0]

theorem published_measurable_oracle_benchmark {I A X : Type*}
    [Fintype I] [Nonempty I] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace X] (μ : I → ℝ) (α : ℝ) (u s : A → I → ℝ)
    (y : A → I → ℝ) (hy : y∈strictDirectSet μ α u) :
    ∃ x∈weakDirectSet μ α u,
      (∀ w∈weakDirectSet μ α u,directSenderObjective μ s w≤directSenderObjective μ s x) ∧
      (∀ (K : I → Measure X) [∀ i,IsProbabilityMeasure (K i)] (act : X → A),
        (∀ a,MeasurableSet {t | act t=a}) →
        (∀ᵐ t ∂signalReference K, weaklyWins μ α u (act t) (signalDensities K t)) →
        (∑ i, μ i*(∫ t,s (act t) i ∂K i))≤directSenderObjective μ s x) ∧
      (∀ ε>0, ∃ z : A → I → ℝ,
        (∀ i,IsProbabilityMeasure (directRecommendationLaw z i)) ∧
        (∀ a,strictlyWins μ α u a (signalDensities (directRecommendationLaw z) a)) ∧
        |(∑ i,μ i*(∫ a,s a i ∂directRecommendationLaw z i))-directSenderObjective μ s x|<ε) := by
  obtain ⟨x,hx,hMax,hNear⟩ := weak_oracle_value_approached_by_actual_finite_signals μ α u s hy
  refine ⟨x,hx,hMax,?_,hNear⟩
  intro K hK act hMeas hBest
  exact measurable_signals_value_le_weak_optimum K act hMeas μ α u s hBest x hMax

#print axioms published_pointwise_logarithmic_adaptive_policy
#print axioms published_measurable_oracle_benchmark
#print axioms published_one_state_pooling_zero_loss
#print axioms likelihood_comparison_iff
#print axioms compact_family_lower_bound
#print axioms state_history_action_implementation
#print axioms AdaptiveProtocol.compact_family_adaptive_lower_bound
#print axioms compact_family_empirical_policy_regret
#print axioms measurable_signal_upper
end
end JointPriorBiasPersuasion
