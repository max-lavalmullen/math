import Mathlib
namespace DecisionDispatch
open Set Finset
noncomputable section
variable {K:Type} [Fintype K] [DecidableEq K]
def publicBitBudgetBox (B:ℝ):Set (K→ℝ):={x|∀ i,x i≤B}
theorem public_bit_budget_box_properties (B:ℝ):
    Convex ℝ (publicBitBudgetBox (K:=K) B) ∧ IsClosed (publicBitBudgetBox (K:=K) B):=by
  constructor
  · intro x hx y hy a b an bn ab i
    change ∀ i,x i≤B at hx
    change ∀ i,y i≤B at hy
    change a*x i+b*y i≤B
    nlinarith [mul_le_mul_of_nonneg_left (hx i) an,mul_le_mul_of_nonneg_left (hy i) bn,congrArg (fun z:ℝ=>z*B) ab]
  · have E:publicBitBudgetBox (K:=K) B=⋂ i:K,{x:K→ℝ|x i≤B}:=by ext x;simp [publicBitBudgetBox]
    rw [E];exact isClosed_iInter fun i=>isClosed_le (by fun_prop) continuous_const
theorem public_bit_pi_linear (f:(K→ℝ)→L[ℝ]ℝ) (x:K→ℝ):
    f x=∑ i,x i*f (Pi.single i 1):=by
  have E:x=∑ i:K,x i • (Pi.single i (1:ℝ):K→ℝ):=by
    ext j
    rw [Finset.sum_apply,sum_eq_single j]
    · simp
    · intro i _ h;simp [Pi.single_eq_of_ne (Ne.symm h)]
    · simp
  conv_lhs=>rw [E]
  rw [map_sum];simp [smul_eq_mul]
/-- Separation from a coordinatewise resource constraint automatically has
nonnegative prices; no assumption of strict feasibility is needed. -/
theorem public_bit_budget_box_dual (B:ℝ) (S:Set (K→ℝ))
    (SC:Convex ℝ S) (SK:IsCompact S) (bad:Disjoint (publicBitBudgetBox B) S):
    ∃ lam:K→ℝ,(∀ i,0≤lam i)∧∀ x∈S,B*(∑ i,lam i)<∑ i,lam i*x i:=by
  obtain ⟨C,Kc⟩:=public_bit_budget_box_properties (K:=K) B
  obtain ⟨f,u,v,low,uv,high⟩:=geometric_hahn_banach_closed_compact C Kc SC SK bad
  let base:K→ℝ:=fun _=>B
  have baseMem:base∈publicBitBudgetBox B:=by intro i;exact le_rfl
  have U:=low base baseMem
  let lam(i:K):ℝ:=f (Pi.single i 1)
  have lamn(i:K):0≤lam i:=by
    by_contra! h
    let t:ℝ:=(u-f base)/(-lam i)+1
    have tp:0≤t:=by unfold t;exact add_nonneg (div_nonneg (sub_nonneg.mpr U.le) (neg_nonneg.mpr h.le)) zero_le_one
    let z:K→ℝ:=base-t • (Pi.single i (1:ℝ):K→ℝ)
    have Z:z∈publicBitBudgetBox B:=by
      intro j
      change B-t*(Pi.single i (1:ℝ):K→ℝ) j≤B
      by_cases H:i=j
      · subst j;simp;linarith
      · simp [Pi.single_eq_of_ne (Ne.symm H)]
    have R:=low z Z
    change f (base-t • (Pi.single i (1:ℝ):K→ℝ))<u at R
    rw [map_sub,map_smul,smul_eq_mul] at R
    change f base-t*lam i<u at R
    have T:t*(-lam i)=u-f base-lam i:=by unfold t;field_simp [ne_of_lt h] <;> ring
    linarith
  refine ⟨lam,lamn,?_⟩
  intro x hx
  have Q:=high x hx
  rw [public_bit_pi_linear f base] at U
  rw [public_bit_pi_linear f x] at Q
  change ∑ i,B*lam i<u at U
  change v<∑ i,x i*lam i at Q
  rw [←mul_sum] at U
  simpa [mul_comm] using U.trans (uv.trans Q)
#print axioms public_bit_budget_box_properties
#print axioms public_bit_pi_linear
#print axioms public_bit_budget_box_dual
end
end DecisionDispatch
