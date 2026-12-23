import MathProofs.PersuasionMeasurableDirect

/-! The weak direct finite-row LP is compact. Its optimum equals the
supremum over strict feasible schemes by the implementable reference
perturbation; arbitrary measurable signals cannot exceed it. -/
namespace JointPriorBiasPersuasion
open Set MeasureTheory
open scoped BigOperators
noncomputable section

variable {I A : Type*} [Fintype I] [Fintype A]

def weakDirectSet (μ : I → ℝ) (α : ℝ) (u : A → I → ℝ) : Set (A → I → ℝ) :=
  {x | DirectRows x ∧ ∀ a, weaklyWins μ α u a (x a)}

def strictDirectSet (μ : I → ℝ) (α : ℝ) (u : A → I → ℝ) : Set (A → I → ℝ) :=
  {x | DirectRows x ∧ (∀ a i, 0<x a i) ∧ ∀ a, strictlyWins μ α u a (x a)}

def directSenderObjective (μ : I → ℝ) (s : A → I → ℝ) (x : A → I → ℝ) : ℝ :=
  ∑ i, μ i*(∑ a, x a i*s a i)

theorem directSenderObjective_continuous (μ : I → ℝ) (s : A → I → ℝ) :
    Continuous (directSenderObjective μ s) := by
  unfold directSenderObjective
  exact continuous_finset_sum _ fun i _ ↦ continuous_const.mul (continuous_finset_sum _ fun a _ ↦
    ((continuous_apply i).comp (continuous_apply a)).mul continuous_const)

theorem weakDirectSet_closed (μ : I → ℝ) (α : ℝ) (u : A → I → ℝ) :
    IsClosed (weakDirectSet μ α u) := by
  have h : weakDirectSet μ α u =
      ((⋂ a : A, ⋂ i : I, {x : A → I → ℝ | 0≤x a i}) ∩
        ⋂ i : I, {x : A → I → ℝ | (∑ a,x a i)=1}) ∩
      (⋂ a : A, ⋂ b : A, {x : A → I → ℝ |
        receiverLikelihoodScore μ (x a) α u b ≤ receiverLikelihoodScore μ (x a) α u a}) := by
    ext x
    simp [weakDirectSet,DirectRows,weaklyWins]
  rw [h]
  refine IsClosed.inter (IsClosed.inter (isClosed_iInter fun a ↦ isClosed_iInter fun i ↦
    isClosed_le continuous_const ((continuous_apply i).comp (continuous_apply a))) ?_) ?_
  · exact isClosed_iInter fun i ↦ isClosed_eq
      (continuous_finset_sum _ (fun a _ ↦ (continuous_apply i).comp (continuous_apply a))) continuous_const
  · exact isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      isClosed_le ((likelihood_score_continuous μ α u b).comp (continuous_apply a))
        ((likelihood_score_continuous μ α u a).comp (continuous_apply a))

theorem weakDirectSet_compact (μ : I → ℝ) (α : ℝ) (u : A → I → ℝ) :
    IsCompact (weakDirectSet μ α u) := by
  let ci : Set (I → ℝ) := Set.pi univ (fun _ : I ↦ Icc (0:ℝ) 1)
  let c : Set (A → I → ℝ) := Set.pi univ (fun _ : A ↦ ci)
  have hc : IsCompact c := isCompact_univ_pi (fun _ ↦ isCompact_univ_pi (fun _ ↦ isCompact_Icc))
  apply hc.of_isClosed_subset (weakDirectSet_closed μ α u)
  intro x hx a _
  intro i _
  have hrow := hx.1.2 i
  exact ⟨hx.1.1 a i, (Finset.single_le_sum (fun b _ ↦ hx.1.1 b i) (Finset.mem_univ a)).trans_eq hrow⟩

theorem strictDirectSet_subset_weak (μ : I → ℝ) (α : ℝ) (u : A → I → ℝ) :
    strictDirectSet μ α u⊆weakDirectSet μ α u :=
  fun x hx ↦ ⟨hx.1,fun a ↦ strictlyWins_weaklyWins μ α u a (x a) (hx.2.2 a)⟩

theorem senderObjective_mix (μ : I → ℝ) (s : A → I → ℝ) (x y : A → I → ℝ) (e : ℝ) :
    directSenderObjective μ s (fun a ↦ (1-e) • x a+e • y a)=
      (1-e)*directSenderObjective μ s x+e*directSenderObjective μ s y := by
  unfold directSenderObjective
  calc
    _ = ∑ i, μ i*((1-e)*(∑ a,x a i*s a i)+e*(∑ a,y a i*s a i)) := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      change ((1-e)*x a i+e*y a i)*s a i=(1-e)*(x a i*s a i)+e*(y a i*s a i)
      ring
    _ = _ := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem strict_direct_near_weak (μ : I → ℝ) (α : ℝ) (u s : A → I → ℝ)
    {x y : A → I → ℝ} (hx : x∈weakDirectSet μ α u) (hy : y∈strictDirectSet μ α u)
    (ε : ℝ) (hε : 0<ε) :
    ∃ z∈strictDirectSet μ α u,
      |directSenderObjective μ s z-directSenderObjective μ s x|<ε := by
  let D := |directSenderObjective μ s y-directSenderObjective μ s x|
  let e := min 1 ε/(2*(1+D))
  have hD : 0≤D := abs_nonneg _
  have hd : 0<2*(1+D) := by linarith
  have he : 0<e := div_pos (lt_min zero_lt_one hε) hd
  have he1 : e≤1 := (div_le_one hd).2 ((min_le_left _ _).trans (by linarith))
  let z := fun a ↦ (1-e) • x a+e • y a
  have hz : z∈strictDirectSet μ α u := strict_direct_mix μ α e u hx.1 hy.1 hx.2 hy.2.1 hy.2.2 he he1
  refine ⟨z,hz,?_⟩
  change |directSenderObjective μ s (fun a ↦ (1-e) • x a+e • y a)-directSenderObjective μ s x|<ε
  rw [senderObjective_mix,show (1-e)*directSenderObjective μ s x+
    e*directSenderObjective μ s y-directSenderObjective μ s x=
    e*(directSenderObjective μ s y-directSenderObjective μ s x) by ring,abs_mul,abs_of_pos he]
  change e*D<ε
  dsimp [e]
  rw [div_mul_eq_mul_div]
  apply (div_lt_iff₀ hd).2
  have H := mul_le_mul_of_nonneg_right (min_le_right 1 ε) hD
  nlinarith [mul_nonneg hε.le hD]

theorem weak_direct_optimum_is_strict_supremum (μ : I → ℝ) (α : ℝ) (u s : A → I → ℝ)
    {y : A → I → ℝ} (hy : y∈strictDirectSet μ α u) :
    ∃ x∈weakDirectSet μ α u, (∀ z∈weakDirectSet μ α u,
      directSenderObjective μ s z≤directSenderObjective μ s x) ∧
      sSup (directSenderObjective μ s '' strictDirectSet μ α u)=directSenderObjective μ s x := by
  have h := strictDirectSet_subset_weak μ α u hy
  obtain ⟨x,hx,hmax⟩ := (weakDirectSet_compact μ α u).exists_isMaxOn ⟨y,h⟩
    (directSenderObjective_continuous μ s).continuousOn
  have hxlim : ∀ z∈weakDirectSet μ α u, directSenderObjective μ s z≤directSenderObjective μ s x :=
    fun z hz ↦ hmax hz
  refine ⟨x,hx,hxlim,?_⟩
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt ((show (strictDirectSet μ α u).Nonempty from ⟨y,hy⟩).image _)
  · rintro _ ⟨z,hz,rfl⟩
    exact hxlim z (strictDirectSet_subset_weak μ α u hz)
  · intro a ha
    obtain ⟨z,hz,H⟩ := strict_direct_near_weak μ α u s hx hy _ (sub_pos.mpr ha)
    exact ⟨directSenderObjective μ s z,⟨z,hz,rfl⟩,by linarith [(abs_lt.mp H).1]⟩

theorem measurable_signals_value_le_weak_optimum {X : Type*} [MeasurableSpace X]
    (K : I → Measure X) [∀ i, IsProbabilityMeasure (K i)] (act : X → A)
    (hM : ∀ a, MeasurableSet {x | act x=a}) (μ : I → ℝ) (α : ℝ) (u s : A → I → ℝ)
    (hbest : ∀ᵐ x ∂signalReference K, weaklyWins μ α u (act x) (signalDensities K x))
    (x : A → I → ℝ) (hmax : ∀ z∈weakDirectSet μ α u,
      directSenderObjective μ s z≤directSenderObjective μ s x) :
    (∑ i, μ i*(∫ x,s (act x) i ∂K i))≤directSenderObjective μ s x := by
  rw [aggregatedSignals_preserves_sender_payoff K act hM μ s]
  exact hmax _ ⟨aggregatedSignals_directRows K act hM,aggregatedSignals_weakly_obedient K act hM μ α u hbest⟩

#print axioms weakDirectSet_compact
#print axioms weak_direct_optimum_is_strict_supremum
#print axioms measurable_signals_value_le_weak_optimum

end
end JointPriorBiasPersuasion
