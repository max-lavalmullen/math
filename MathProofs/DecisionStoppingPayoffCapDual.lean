import MathProofs.DecisionStoppingPayoffSpecificCap
import MathProofs.DecisionStoppingFiniteMinimax
namespace DecisionStoppingGeneralPayoff
noncomputable section
open Finset Set MeasureTheory Filter
open scoped MeasureTheory
/-- The posterior cap equals the minimax regret of a blind randomized
action. This is a decision-specific quantity, not a state-count bound. -/
theorem posterior_cap_iff_blind {S A:Type*} [Fintype S] [Fintype A] [Nonempty S]
    (loss:S→A→ℝ) (L:ℝ):
    (∀ p:S→ℝ,(∀ s,0≤p s)→(∑ s,p s)=1→∃ a,∑ s,p s*loss s a≤L) ↔
    ∃ w:A→ℝ,(∀ a,0≤w a) ∧ (∑ a,w a)=1 ∧ ∀ s,∑ a,w a*loss s a≤L:=by
  classical
  constructor
  · intro H
    let K:Set (A→ℝ):={x|∃ p:S→ℝ,(∀ s,0≤p s)∧(∑ s,p s)=1∧
       ∀ a,x a= -(∑ s,p s*loss s a)}
    have ne:K.Nonempty:=by
      let s:S:=Classical.choice inferInstance
      refine ⟨fun a=> -loss s a,Pi.single s 1,?_,?_,?_⟩
      · intro i; simp [Pi.single_apply]; split <;> norm_num
      · simp [Pi.single_apply]
      · intro a; simp [Pi.single_apply,ite_mul]
    have cv : Convex ℝ K :=by
      intro x hx y hy a b ha hb hab
      obtain ⟨p,pn,pt,pe⟩:=hx
      obtain ⟨q,qn,qt,qe⟩:=hy
      refine ⟨fun s=>a*p s+b*q s,fun s=>add_nonneg (mul_nonneg ha (pn s)) (mul_nonneg hb (qn s)),?_,?_⟩
      · rw [sum_add_distrib,←mul_sum,←mul_sum,pt,qt,mul_one,mul_one,hab]
      · intro i
        change a*x i+b*y i= -(∑ s,(a*p s+b*q s)*loss s i)
        rw [pe,qe]
        simp_rw [add_mul,mul_assoc,sum_add_distrib,←mul_sum]
        ring
    have T:∀ x∈K,∃ a,-L≤x a:=by
      rintro x ⟨p,pn,pt,pe⟩
      obtain ⟨a,h⟩:=H p pn pt
      exact ⟨a,by rw [pe];linarith⟩
    obtain ⟨w,wn,wt,wh⟩:=DecisionStoppingMinimax.robust_mixture_threshold K cv ne (-L) T
    refine ⟨w,wn,wt,fun s=>?_⟩
    have hk:(fun a=> -loss s a)∈K:=by
      refine ⟨Pi.single s 1,?_,?_,?_⟩
      · intro i; simp [Pi.single_apply]; split <;> norm_num
      · simp [Pi.single_apply]
      · intro a; simp [Pi.single_apply,ite_mul]
    have E:=wh _ hk
    simp only [mul_neg,sum_neg_distrib] at E
    linarith
  · rintro ⟨w,wn,wt,wh⟩ p pn pt
    have B:∑ a,w a*(∑ s,p s*loss s a)≤L:=by
      simp_rw [mul_sum]
      rw [sum_comm]
      calc
        (∑ s,∑ a,w a*(p s*loss s a))=∑ s,p s*(∑ a,w a*loss s a):=by
          apply sum_congr rfl; intro s _; rw [mul_sum]; apply sum_congr rfl; intro a _; ring
        _≤∑ s,p s*L:=sum_le_sum fun s _=>mul_le_mul_of_nonneg_left (wh s) (pn s)
        _=L:=by rw [←sum_mul,pt,one_mul]
    by_contra! H
    have N:Nonempty A:=by
      by_contra N
      letI : IsEmpty A:=not_nonempty_iff.mp N
      simp at wt
    obtain ⟨a,ha,hm⟩:=exists_min_image (univ:Finset A) (fun a=>∑ s,p s*loss s a)
      (by exact univ_nonempty)
    have E:∑ a',w a'*(∑ s,p s*loss s a)≤∑ a',w a'*(∑ s,p s*loss s a') :=
      sum_le_sum fun a' h=>mul_le_mul_of_nonneg_left (hm a' h) (wn a')
    rw [←sum_mul,wt,one_mul] at E
    linarith [H a]
/-- Zero cap exactly when the same action attains the oracle in every
state. It is not necessary to invoke a limiting normalization. -/
theorem zero_cap_iff_universal_action {S A:Type*} [Fintype S] [Fintype A] [Nonempty S]
    (loss:S→A→ℝ) (N:∀ s a,0≤loss s a):
    (∀ p:S→ℝ,(∀ s,0≤p s)→(∑ s,p s)=1→∃ a,∑ s,p s*loss s a≤0) ↔
      ∃ a,∀ s,loss s a=0:=by
  constructor
  · intro H
    have C : 0<(Fintype.card S:ℝ):=by exact_mod_cast Fintype.card_pos
    obtain ⟨a,ha⟩:=H (fun _=>1/(Fintype.card S:ℝ)) (fun _=>by positivity)
      (by rw [sum_const,nsmul_eq_mul,card_univ];field_simp)
    refine ⟨a,fun s=>?_⟩
    have T:=single_le_sum (fun i (_:i∈(univ:Finset S))=>mul_nonneg (by positivity : 0≤1/(Fintype.card S:ℝ)) (N i a)) (mem_univ s)
    have Q:1/(Fintype.card S:ℝ)*loss s a≤0:=T.trans ha
    apply le_antisymm _ (N s a)
    by_contra! hp
    exact (not_lt_of_ge Q) (mul_pos (div_pos zero_lt_one C) hp)
  · rintro ⟨a,ha⟩ p _ _
    exact ⟨a,by simp [ha]⟩
#print axioms posterior_cap_iff_blind
#print axioms zero_cap_iff_universal_action
end
end DecisionStoppingGeneralPayoff
