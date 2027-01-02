import MathProofs.DecisionDispatchPersuasionThresholdLower
import MathProofs.DecisionDispatchPersuasionBoundary
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
/-- Every feasible positive boundary demand is approximated by genuinely
strict outward-obedient signals at every sufficiently large horizon. -/
theorem persuasion_threshold_boundary_approximation (p:ℝ) (hp:0 < p) (hp1:p<1)
    (s:ℕ) (hs:0 < s) (b y:J→ℝ) (bp:∀ j,0 < b j)
    (yl:∀ j,-p<y j) (yu:∀ j,y j<1-p) (yn:∀ j,y j≠0)
    (x:ℝ×ℝ) (hx:x∈persuasionJoint p (1-p) (2*s) b y)
    (pos:0 < x.2+persuasionResidual p (1-p) x.1)
    (budget:x.2+persuasionResidual p (1-p) x.1≤(s.factorial:ℝ)*(p*(1-p))^s)
    (ε:ℝ) (ep:0 < ε):
    ∀ᶠ n:ℕ in atTop, ∃ (Ω:Type) (_:Fintype Ω) (μ:Ω→ℝ) (F:Ω→Fin n→Bool)
      (w:J→Ω→ℝ),
      (∀ v,0≤μ v) ∧ (∑ v,μ v=1) ∧ biasedMarginal p μ F (2*s+1) ∧
      (∀ j v,0≤w j v) ∧ (∀ v,∑ j,w j v≤μ v) ∧
      (∀ j,|(n:ℝ)^s*(∑ v,w j v)-b j| < ε) ∧
      (∀ j,0 < y j*((∑ v,w j v*centeredFraction p (F v))/(∑ v,w j v)-y j)):=by
  let M:ℝ:=1+∑ j,b j
  have MP:0 < M:=by unfold M;have N:0≤∑ j,b j:=sum_nonneg fun j _=>(bp j).le;linarith
  obtain ⟨r,rp,ru,rr,HR,PC,BC⟩:=persuasion_boundary_contract p (1-p) _ (2*s) b y x hx pos budget (ε/M) (div_pos ep MP)
  filter_upwards [persuasion_threshold_strict_sufficient p hp hp1 s hs (fun j=>r*b j) y
    (fun j=>mul_pos rp (bp j)) yl yu yn (r • x) HR PC BC] with n H
  obtain ⟨Ω,inst,μ,F,w,mn,ms,B,wn,row,Mass,K⟩:=H
  letI:Fintype Ω:=inst
  refine ⟨Ω,inst,μ,F,w,mn,ms,B,wn,row,?_,K⟩
  intro j
  rw [Mass j]
  have N:0≤(1-r)*b j:=mul_nonneg (sub_nonneg.mpr ru.le) (bp j).le
  have E:r*b j-b j= -((1-r)*b j):=by ring
  rw [E,abs_neg,abs_of_nonneg N]
  have K:b j≤M:=by
    have H:b j≤∑ k,b k:=single_le_sum (fun k _=>(bp k).le) (mem_univ j)
    unfold M;linarith
  calc
    _≤(1-r)*M:=mul_le_mul_of_nonneg_left K (sub_nonneg.mpr ru.le)
    _<ε:= (lt_div_iff₀ MP).mp (by linarith)
#print axioms persuasion_threshold_boundary_approximation
end
end DecisionDispatch
