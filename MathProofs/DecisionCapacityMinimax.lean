import MathProofs.DecisionCapacityEnvelope
import MathProofs.DecisionStoppingFiniteMinimax
namespace DecisionCapacity
open Finset Set
noncomputable section
variable {K X A Z : Type} [Fintype K] [Fintype X] [Fintype A] [Fintype Z]
  [DecidableEq K] [DecidableEq X] [DecidableEq A] [DecidableEq Z]
  [Nonempty K] [Nonempty A] [Nonempty Z]

def PriorOK (q : K→ℝ) : Prop := (∀ k,0≤q k)∧(∑ k,q k=1)
def priorSet (K : Type) [Fintype K] : Set (K→ℝ) := {q | PriorOK q}

theorem priorSet_convex : Convex ℝ (priorSet K) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨XN,XS⟩:=hx
  obtain ⟨YN,YS⟩:=hy
  constructor
  · intro k;change 0≤a*x k+b*y k
    exact add_nonneg (mul_nonneg ha (XN k)) (mul_nonneg hb (YN k))
  · change (∑ k,(a*x k+b*y k))=1
    rw [sum_add_distrib,←mul_sum,←mul_sum,XS,YS,mul_one,mul_one,hab]

theorem priorSet_nonempty : (priorSet K).Nonempty := by
  classical
  let k:K:=Classical.choice inferInstance
  refine ⟨fun j=>if j=k then 1 else 0,?_,?_⟩
  · intro j;change 0≤(if j=k then (1:ℝ) else 0);split <;> norm_num
  · simp

def planScore (W : K→X→A→ℝ) (q : K→ℝ) (p : (X→Z)×(Z→A)) : ℝ :=
  ∑ k,q k*purePayoff W p.1 p.2 k

theorem planScore_convex (W : K→X→A→ℝ) :
    Convex ℝ ((fun q:K→ℝ=>planScore (Z:=Z) W q) '' priorSet K) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨qx,HX,rfl⟩:=hx
  obtain ⟨qy,HY,rfl⟩:=hy
  refine ⟨a • qx+b • qy,priorSet_convex HX HY ha hb hab,?_⟩
  ext p
  unfold planScore
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib]
  simp_rw [mul_assoc,←mul_sum]

theorem prior_threshold_to_pure_mix (W : K→X→A→ℝ) (v : ℝ)
    (H : ∀ q:K→ℝ,PriorOK q → ∃ d:Z→A,v≤bookValue W q d) :
    ∃ π:((X→Z)×(Z→A))→ℝ,(∀ p,0≤π p)∧(∑ p,π p=1)∧
      ∀ k,v≤∑ p,π p*purePayoff W p.1 p.2 k := by
  classical
  let B: Set (((X→Z)×(Z→A))→ℝ):=(fun q:K→ℝ=>planScore W q) '' priorSet K
  have Bconv : Convex ℝ B := planScore_convex W
  have Bne : B.Nonempty := (priorSet_nonempty (K:=K)).image _
  have Pass : ∀ s∈B,∃ p,v≤s p := by
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨d,hd⟩:=H q hq
    obtain ⟨e,he⟩:=book_attained W q d
    exact ⟨(e,d),by change v≤∑ k,q k*purePayoff W e d k;rw [he];exact hd⟩
  obtain ⟨π,PN,PS,PV⟩:=DecisionStoppingMinimax.robust_mixture_threshold B Bconv Bne v Pass
  refine ⟨π,PN,PS,fun k=>?_⟩
  let q:K→ℝ:=fun j=>if j=k then 1 else 0
  have Q : q∈priorSet K := by
    constructor
    · intro j;unfold q;split <;> norm_num
    · simp [q]
  have V := PV (planScore W q) ⟨q,Q,rfl⟩
  simpa [planScore,q] using V

def SharedPass (W : K→X→A→ℝ) (v : ℝ) : Prop :=
  ∃ (U : Type) (I : Fintype U) (π : U→ℝ) (E : U→X→Z→ℝ) (D : U→Z→A→ℝ),
    (∀ u,0≤π u)∧(@Finset.univ U I).sum π=1∧
    (∀ u x z,0≤E u x z)∧(∀ u x,∑ z,E u x z=1)∧
    (∀ u z a,0≤D u z a)∧(∀ u z,∑ a,D u z a=1)∧
    ∀ k,v≤(@Finset.univ U I).sum (fun u=>π u*payoff W (E u) (D u) k)

theorem shared_pass_iff_prior (W : K→X→A→ℝ) (v : ℝ) :
    SharedPass (Z:=Z) W v ↔ ∀ q:K→ℝ,PriorOK q→∃ d:Z→A,v≤bookValue W q d := by
  classical
  constructor
  · rintro ⟨U,I,π,E,D,PN,PS,EN,ES,DN,DS,V⟩ q ⟨QN,QS⟩
    letI:=I
    obtain ⟨d,_,H⟩:=exists_max_image univ (fun d:Z→A=>bookValue W q d) univ_nonempty
    have J(u:U): (∑ k,q k*payoff W (E u) (D u) k)≤bookValue W q d:=by
      obtain ⟨b,hb⟩:=prior_book_bound W q (E u) (D u) (EN u) (ES u) (DN u) (DS u)
      exact hb.trans (H b (mem_univ _))
    refine ⟨d,?_⟩
    calc
      v = ∑ k,q k*v := by rw [←sum_mul,QS,one_mul]
      _ ≤ ∑ k,q k*(∑ u,π u*payoff W (E u) (D u) k) := sum_le_sum fun k _=>mul_le_mul_of_nonneg_left (V k) (QN k)
      _ = ∑ u,π u*(∑ k,q k*payoff W (E u) (D u) k) := by
        simp_rw [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl;intro u _
        apply sum_congr rfl;intro k _;ring
      _ ≤ ∑ u,π u*bookValue W q d := sum_le_sum fun u _=>mul_le_mul_of_nonneg_left (J u) (PN u)
      _ = _ := by rw [←sum_mul,PS,one_mul]
  · intro H
    obtain ⟨π,PN,PS,V⟩:=prior_threshold_to_pure_mix W v H
    let E : ((X→Z)×(Z→A))→X→Z→ℝ := fun p x z=>if z=p.1 x then 1 else 0
    let D : ((X→Z)×(Z→A))→Z→A→ℝ := fun p z a=>if a=p.2 z then 1 else 0
    refine ⟨_,inferInstance,π,E,D,PN,PS,?_,?_,?_,?_,fun k=>?_⟩
    · intro p x z;unfold E;split <;> norm_num
    · intro p x;simp [E]
    · intro p z a;unfold D;split <;> norm_num
    · intro p z;simp [D]
    · simp_rw [E,D,pure_kernel_identity];exact V k

#print axioms prior_threshold_to_pure_mix
#print axioms shared_pass_iff_prior
end
end DecisionCapacity
