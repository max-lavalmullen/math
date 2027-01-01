import MathProofs.DecisionDispatchExactDual
namespace DecisionDispatch
open Finset Set
noncomputable section
variable {I C:Type} [Fintype I] [Fintype C] [DecidableEq C]
/-- A complete description of the maximizing face from any exact upper
majorant: equality holds precisely when all positively weighted atoms are
contact points. This is independent of degeneracy of the moment constraints. -/
theorem finite_moment_contact_iff (a:I→C→ℝ) (b:C→ℝ) (f:I→ℝ) (B:ℝ)
    (lam:C→ℝ) (major:∀ i,f i ≤ B+∑ c,lam c*(b c-a i c))
    (p:I→ℝ) (hp:p∈finiteMomentSet a b):
    (∑ i,p i*f i)=B ↔ ∀ i,0<p i→f i=B+∑ c,lam c*(b c-a i c) := by
  let h:I→ℝ:=majorantLinear a b (B,lam)
  have hm:∀ i,f i ≤ h i:=major
  have mean:(∑ i,p i*h i)=B:=majorant_mean a b p hp (B,lam)
  have pn:∀ i,0 ≤ p i:=hp.1
  have gap:(∑ i,p i*(h i-f i))=B-∑ i,p i*f i:=by
    simp_rw [mul_sub,sum_sub_distrib];rw [mean]
  have nonneg:∀ i,0 ≤ p i*(h i-f i):=fun i=>mul_nonneg (pn i) (sub_nonneg.mpr (hm i))
  constructor
  · intro E i pi
    have Z:∑ i,p i*(h i-f i)=0:=by rw [gap,E,sub_self]
    have U:p i*(h i-f i) ≤ 0:=by
      have U:=single_le_sum (fun j _=>nonneg j) (mem_univ i)
      rwa [Z] at U
    change f i=h i
    have P:0 ≤ h i-f i:=sub_nonneg.mpr (hm i)
    have Q:h i-f i=0:=by
      by_contra! z
      have hpos:0<h i-f i:=lt_of_le_of_ne P (Ne.symm z)
      exact (not_lt_of_ge U) (mul_pos pi hpos)
    linarith
  · intro E
    have Z:∑ i,p i*(h i-f i)=0:=by
      apply sum_eq_zero;intro i _
      by_cases H:0<p i
      · have C:f i=h i:=E i H
        rw [C,sub_self,mul_zero]
      · have pz:p i=0:=le_antisymm (le_of_not_gt H) (pn i)
        rw [pz,zero_mul]
    rw [gap] at Z;linarith
#print axioms finite_moment_contact_iff
end
end DecisionDispatch
