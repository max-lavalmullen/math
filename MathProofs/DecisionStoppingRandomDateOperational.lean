import MathProofs.DecisionStoppingFiniteMinimax
import MathProofs.DecisionStoppingCompatibilitySandwich
namespace DecisionStoppingMinimax
noncomputable section
open Finset Set
/-- Finite nature law vectors; a pure action plan for each date,
with arbitrary finite history spaces. Mixed plans are chosen before
the date, independently of the law and observations. -/
def gross {I X:Type*} {P:I→Type*} [Fintype I] [Fintype X]
    (α:I→ℝ) (reward:(i:I)→P i→X→ℝ) (x:X→ℝ) (p:(i:I)→P i):ℝ :=
  ∑ i,α i*(∑ j,x j*reward i (p i) j)

theorem gross_convex_image {I X:Type*} {P:I→Type*}
    [Fintype I] [Fintype X] (α:I→ℝ) (reward:(i:I)→P i→X→ℝ)
    (K:Set (X→ℝ)) (hK:Convex ℝ K):
    Convex ℝ ((fun x:(X→ℝ)=>gross α reward x) '' K):=by
  intro x hx y hy a b ha hb hab
  obtain ⟨x,hx,rfl⟩:=hx
  obtain ⟨y,hy,rfl⟩:=hy
  refine ⟨a • x+b • y,hK hx hy ha hb hab,?_⟩
  ext p
  unfold gross
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul]
  simp_rw [mul_assoc,sum_add_distrib,←mul_sum]
  simp_rw [mul_add,sum_add_distrib]
  congr 1 <;> rw [mul_sum] <;> apply sum_congr rfl <;> intro i _ <;> ring

/-- Exact weighted maximum: the maximizers for the individual dates
can be selected simultaneously in one pure contingent plan. -/
theorem gross_attained {I X:Type*} {P:I→Type*} [Fintype I] [Fintype X]
    (α:I→ℝ) (reward:(i:I)→P i→X→ℝ) (x:X→ℝ) (v:I→ℝ)
    (H:∀ i,∃ p:P i,∑ j,x j*reward i p j=v i):
    ∃ p:(i:I)→P i,gross α reward x p=∑ i,α i*v i:=by
  choose p hp using H
  exact ⟨p,by unfold gross; simp_rw [hp]⟩

/-- Operational minimax bridge: any adaptive lower guarantee bounded
law-wise by the weighted date maxima transfers to a common mixed
date-contingent plan with exactly that gross guarantee. -/
theorem transfer_to_random_date {I X:Type*} {P:I→Type*}
    [Fintype I] [Fintype X] [∀ i,Fintype (P i)] [DecidableEq I]
    (α:I→ℝ) (reward:(i:I)→P i→X→ℝ)
    (K:Set (X→ℝ)) (hK:Convex ℝ K) (ne:K.Nonempty)
    (v:(X→ℝ)→I→ℝ) (R:ℝ)
    (att:∀ x∈K,∀ i,∃ p:P i,∑ j,x j*reward i p j=v x i)
    (upper:∀ x∈K,R≤∑ i,α i*v x i):
    ∃ w:((i:I)→P i)→ℝ, (∀ p,0≤w p) ∧ (∑ p,w p)=1 ∧
      ∀ x∈K,R≤∑ p,w p*gross α reward x p:=by
  classical
  let Q:= (fun x:(X→ℝ)=>gross α reward x) '' K
  have hQ:Convex ℝ Q:=gross_convex_image α reward K hK
  have nQ:Q.Nonempty:=ne.image _
  have H:∀ a∈Q,∃ p,R≤a p:=by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨p,hp⟩:=gross_attained α reward x (v x) (att x hx)
    refine ⟨p,?_⟩
    change R≤gross α reward x p
    rw [hp];exact upper x hx
  obtain ⟨w,wn,wt,wh⟩:=robust_mixture_threshold Q hQ nQ R H
  exact ⟨w,wn,wt,fun x hx=>wh _ ⟨x,hx,rfl⟩⟩

/-- The induced distribution of action plans is independent of the date
lottery. Its date marginal is precisely the ex ante choice probability. -/
theorem date_plan_marginal {I D:Type*} [Fintype D]
    (α:I→ℝ) (w:D→ℝ) (wt:∑ p,w p=1) (i:I):
    ∑ p,α i*w p=α i:=by rw [←mul_sum,wt,mul_one]

/-- Subtract the fee of the independent date lottery. -/
theorem transfer_net {I X:Type*} {P:I→Type*}
    [Fintype I] [Fintype X] [∀ i,Fintype (P i)] [DecidableEq I]
    (α c:I→ℝ) (reward:(i:I)→P i→X→ℝ)
    (K:Set (X→ℝ)) (hK:Convex ℝ K) (ne:K.Nonempty)
    (v:(X→ℝ)→I→ℝ) (R:ℝ)
    (att:∀ x∈K,∀ i,∃ p:P i,∑ j,x j*reward i p j=v x i)
    (upper:∀ x∈K,R≤∑ i,α i*v x i):
    ∃ w:((i:I)→P i)→ℝ, (∀ p,0≤w p) ∧ (∑ p,w p)=1 ∧
      ∀ x∈K,R-(∑ i,α i*c i)≤∑ p,w p*(gross α reward x p-(∑ i,α i*c i)):=by
  obtain ⟨w,wn,wt,wh⟩:=transfer_to_random_date α reward K hK ne v R att upper
  refine ⟨w,wn,wt,fun x hx=>?_⟩
  simp_rw [mul_sub,sum_sub_distrib]
  rw [←sum_mul,wt,one_mul]
  exact sub_le_sub_right (wh x hx) _
#print axioms gross_convex_image
#print axioms gross_attained
#print axioms transfer_to_random_date
#print axioms date_plan_marginal
#print axioms transfer_net
end
end DecisionStoppingMinimax
