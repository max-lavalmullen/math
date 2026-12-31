import MathProofs.DecisionNoisyFeedbackWeighted
import Mathlib.Analysis.Convex.Topology
namespace DecisionNoisyFeedback
open Finset Set
noncomputable section
variable {X B Y M : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype Y] [DecidableEq Y]
  [Fintype M] [DecidableEq M] [Nonempty M]

def bestPure (Q:B→Y→ℝ) (q:ContextPoint X→ℝ) : ℝ :=
  (univ:Finset (Tables X B Y M)).sup' univ_nonempty (purePlanScore Q q)

theorem prior_compact (C:Set (ContextPoint X)) : IsCompact (familyPriorSet C) := by
  have E : familyPriorSet C = stdSimplex ℝ (ContextPoint X) ∩
      ⋂ i : {i : ContextPoint X // i∉C}, {q:ContextPoint X→ℝ | q i=0} := by
    ext q
    simp only [familyPriorSet,FamilyPrior,stdSimplex,mem_setOf_eq,mem_inter_iff,mem_iInter]
    constructor
    · rintro ⟨a,b,c⟩
      exact ⟨⟨a,b⟩,fun i=>c i i.property⟩
    · rintro ⟨⟨a,b⟩,c⟩
      exact ⟨a,b,fun i hi=>c ⟨i,hi⟩⟩
  rw [E]
  exact (isCompact_stdSimplex _).inter_right (isClosed_iInter fun i=>isClosed_eq (continuous_apply i.val) continuous_const)

theorem best_pure_continuous (Q:B→Y→ℝ) :
    Continuous (bestPure (X:=X) (M:=M) Q) := by
  unfold bestPure
  apply Continuous.finset_sup'_apply
  intro t _
  unfold purePlanScore weightedScore
  exact continuous_finset_sum _ fun i _=> (continuous_apply i).mul continuous_const

theorem best_pure_encoder (Q:B→Y→ℝ) (q:ContextPoint X→ℝ):
    (∃ e:Y→X→M,bestPure (M:=M) Q q=weightedEnvelope Q e q) ∧
      (∀ e:Y→X→M,weightedEnvelope Q e q≤bestPure (M:=M) Q q) := by
  have L (e:Y→X→M) : weightedEnvelope Q e q≤bestPure (M:=M) Q q := by
    let p:=weightedGreedy Q e q
    let t:Tables X B Y M:=(p.feedback,(fun a=>p.encoder a.1 a.2,fun a=>p.decoder a.1 a.2.1 a.2.2))
    have A : purePlanScore Q q t≤bestPure (M:=M) Q q := le_sup' _ (mem_univ t)
    change weightedScore Q p q≤_ at A
    rwa [weighted_score_attained] at A
  refine ⟨?_,L⟩
  obtain ⟨t,ht,h⟩:=exists_max_image univ (purePlanScore (M:=M) Q q) univ_nonempty
  have A : bestPure (M:=M) Q q≤purePlanScore Q q t := by
    unfold bestPure
    exact sup'_le _ _ h
  refine ⟨(tableProtocol t).encoder,le_antisymm ?_ (L _)⟩
  exact A.trans (weighted_score_upper Q _ q)

theorem attained_family_value (Q:B→Y→ℝ) (C:Set (ContextPoint X)) (CN:C.Nonempty) :
    ∃ q,FamilyPrior C q ∧ ∃ e:Y→X→M,
      (∀ e':Y→X→M,weightedEnvelope Q e' q≤weightedEnvelope Q e q) ∧
      (∀ r,FamilyPrior C r→∃ e':Y→X→M,weightedEnvelope Q e q≤weightedEnvelope Q e' r) ∧
      (∀ v:ℝ,SharedFamilyPass (M:=M) Q C v↔v≤weightedEnvelope Q e q) := by
  obtain ⟨i,hi⟩:=CN
  have N : (familyPriorSet C).Nonempty := ⟨_,family_prior_dirac C i hi⟩
  obtain ⟨q,hq,hmin⟩:=(prior_compact C).exists_isMinOn N (best_pure_continuous (M:=M) Q).continuousOn
  obtain ⟨⟨e,he⟩,H⟩:=best_pure_encoder (M:=M) Q q
  have L (r:ContextPoint X→ℝ) (hr:FamilyPrior C r) :
      ∃ e':Y→X→M,weightedEnvelope Q e q≤weightedEnvelope Q e' r := by
    obtain ⟨⟨e',he'⟩,_⟩:=best_pure_encoder (M:=M) Q r
    exact ⟨e',by rw [←he,←he'];exact hmin hr⟩
  refine ⟨q,hq,e,fun e'=>by rw [←he];exact H e',L,fun v=>?_⟩
  rw [shared_family_threshold Q C ⟨i,hi⟩]
  exact ⟨fun hv=>by obtain ⟨e',hv'⟩:=hv q hq;exact hv'.trans (by rw [←he];exact H e'),
    fun hv r hr=>by obtain ⟨e',hr'⟩:=L r hr;exact ⟨e',hv.trans hr'⟩⟩
#print axioms attained_family_value
end
end DecisionNoisyFeedback
