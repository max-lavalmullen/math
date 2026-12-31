import MathProofs.DecisionStoppingPayoffCapDual
import Mathlib.Analysis.Convex.Topology
namespace DecisionStoppingGeneralPayoff
noncomputable section
open Finset Set
theorem posterior_cap_attained {S A:Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (loss:S→A→ℝ):
    ∃ (L:ℝ) (p:S→ℝ) (a:A),(∀ s,0≤p s) ∧ (∑ s,p s)=1 ∧
      (∀ b,L≤∑ s,p s*loss s b) ∧ (∑ s,p s*loss s a)=L ∧
      (∀ q:S→ℝ,(∀ s,0≤q s)→(∑ s,q s)=1→∃ b,∑ s,q s*loss s b≤L):=by
  classical
  let f (p:S→ℝ):ℝ:=univ.inf' univ_nonempty (fun a:A=>∑ s,p s*loss s a)
  have C:Continuous f:=by
    apply Continuous.finset_inf'_apply
    intro a _
    exact continuous_finset_sum _ (fun s _=>(continuous_apply s).mul continuous_const)
  have NE:(stdSimplex ℝ S).Nonempty:=by
    let s:S:=Classical.choice inferInstance
    refine ⟨Pi.single s 1,?_,?_⟩
    · intro i;simp [Pi.single_apply];split <;> norm_num
    · simp [Pi.single_apply]
  obtain ⟨p,hp,H⟩:=(isCompact_stdSimplex S).exists_isMaxOn NE C.continuousOn
  obtain ⟨a,_,ha⟩:=exists_mem_eq_inf' (s:=univ) univ_nonempty (fun a:A=>∑ s,p s*loss s a)
  refine ⟨f p,p,a,hp.1,hp.2,fun b=>inf'_le _ (mem_univ b),ha.symm,?_⟩
  intro q qn qt
  obtain ⟨b,_,hb⟩:=exists_mem_eq_inf' (s:=univ) univ_nonempty (fun a:A=>∑ s,q s*loss s a)
  exact ⟨b,hb.symm.trans_le (H (show q∈stdSimplex ℝ S from ⟨qn,qt⟩))⟩
#print axioms posterior_cap_attained
end
end DecisionStoppingGeneralPayoff
