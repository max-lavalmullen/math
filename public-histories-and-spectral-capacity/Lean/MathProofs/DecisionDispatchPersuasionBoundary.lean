import MathProofs.DecisionDispatchPersuasionRegionLower
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
theorem persuasion_joint_scale (p q r:ℝ) (m:ℕ) (b y:J→ℝ) (x:ℝ×ℝ)
    (hx:x∈persuasionJoint p q m b y):
    r • x∈persuasionJoint p q m (fun j=>r*b j) y:=by
  obtain ⟨z,hz,rfl⟩:=hx
  refine ⟨z,hz,?_⟩
  rw [Finset.smul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_smul]

theorem persuasion_residual_scale (p q r H:ℝ) (rn:0≤r):
    persuasionResidual p q (r*H)=r*persuasionResidual p q H:=by
  unfold persuasionResidual
  rw [show r*H/p=r*(H/p) by ring,show -(r*H)/q=r*(-H/q) by ring]
  exact (Monotone.map_max (fun x y h=>mul_le_mul_of_nonneg_left h rn)).symm

/-- Any nonzero posterior demand has a strictly positive joint even cost. -/
theorem persuasion_joint_positive_cost (p q:ℝ) (s:ℕ) (hs:0 < s) (b y:J→ℝ)
    (bn:∀ j,0≤b j) (x:ℝ×ℝ) (hx:x∈persuasionJoint p q (2*s) b y)
    (j:J) (bj:0 < b j) (yj:y j≠0):
    0 < x.2:=by
  obtain ⟨I,inst,w,t,L,wn,tl,tu,WM,MY,OO,EE⟩:=persuasion_joint_finite p q (2*s) b y bn x hx
  letI:Fintype I:=inst
  have pn(i:I):0≤w i*(t i)^(2*s):=mul_nonneg (wn i) (by rw [pow_mul];positivity)
  have P:0≤∑ i,w i*(t i)^(2*s):=sum_nonneg fun i _=>pn i
  rw [←EE]
  by_contra! H
  have Z:∑ i,w i*(t i)^(2*s)=0:=le_antisymm H P
  have E(i:I):w i*(t i)^(2*s)=0:=by
    have K:=single_le_sum (fun k _=>pn k) (mem_univ i)
    change w i*(t i)^(2*s)≤∑ k,w k*(t k)^(2*s) at K
    linarith [pn i]
  have Q(i:I):w i*(if L i=j then 1 else 0)*t i=0:=by
    rcases mul_eq_zero.mp (E i) with W|T
    · rw [W,zero_mul,zero_mul]
    · have T0:t i=0:=pow_eq_zero T
      rw [T0,mul_zero]
  have A:=MY j
  simp_rw [Q,sum_const_zero] at A
  exact (mul_ne_zero (ne_of_gt bj) yj) A.symm

/-- Every positive boundary moment budget is a limit of strict budgets
without changing any target posterior means. -/
theorem persuasion_boundary_contract (p q B:ℝ) (m:ℕ) (b y:J→ℝ) (x:ℝ×ℝ)
    (hx:x∈persuasionJoint p q m b y)
    (cost:0 < x.2+persuasionResidual p q x.1)
    (leB:x.2+persuasionResidual p q x.1≤B) (ε:ℝ) (ep:0 < ε):
    ∃ r:ℝ,0 < r ∧ r < 1 ∧ 1-ε < r ∧
      r • x∈persuasionJoint p q m (fun j=>r*b j) y ∧
      0 < (r • x).2+persuasionResidual p q (r • x).1 ∧
      (r • x).2+persuasionResidual p q (r • x).1<B:=by
  let r:=1-min ε 1 / 2
  have M:0 < min ε 1:=lt_min ep zero_lt_one
  have N:min ε 1≤1:=min_le_right _ _
  have E:min ε 1≤ε:=min_le_left _ _
  have rp:0 < r:=by unfold r;linarith
  have ru:r < 1:=by unfold r;linarith
  have rr:1-ε < r:=by unfold r;linarith
  have S:(r • x).2+persuasionResidual p q (r • x).1=r*(x.2+persuasionResidual p q x.1):=by
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,persuasion_residual_scale p q r x.1 rp.le]
    ring
  refine ⟨r,rp,ru,rr,persuasion_joint_scale p q r m b y x hx,?_,?_⟩
  · rw [S];exact mul_pos rp cost
  · rw [S]
    exact (show r*(x.2+persuasionResidual p q x.1)<1*(x.2+persuasionResidual p q x.1) from
      mul_lt_mul_of_pos_right ru cost).trans_le (by simpa using leB)
#print axioms persuasion_joint_scale
#print axioms persuasion_residual_scale
#print axioms persuasion_joint_positive_cost
#print axioms persuasion_boundary_contract
end
end DecisionDispatch
