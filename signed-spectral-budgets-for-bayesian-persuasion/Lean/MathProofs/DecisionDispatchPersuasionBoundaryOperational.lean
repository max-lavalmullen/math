import MathProofs.DecisionDispatchPersuasionBoundary
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
/-- For a feasible positive boundary budget, every tolerance is achieved
at every sufficiently large horizon (not merely along a subsequence).
The witness is an actual finite marginal law and posterior experiment. -/
theorem persuasion_odd_boundary_approximation (p:ℝ) (hp:0 < p) (hp1:p<1)
    (s:ℕ) (hs:0 < s) (b y:J→ℝ) (bn:∀ j,0≤b j)
    (x:ℝ×ℝ) (hx:x∈persuasionJoint p (1-p) (2*s) b y)
    (pos:0 < x.2+persuasionResidual p (1-p) x.1)
    (budget:x.2+persuasionResidual p (1-p) x.1≤(s.factorial:ℝ)*(p*(1-p))^s)
    (ε:ℝ) (ep:0 < ε):
    ∀ᶠ n:ℕ in atTop, ∃ (Ω:Type) (_:Fintype Ω) (μ:Ω→ℝ) (F:Ω→Fin n→Bool)
      (w:J→Ω→ℝ),
      (∀ v,0≤μ v) ∧ (∑ v,μ v=1) ∧ biasedMarginal p μ F (2*s+1) ∧
      (∀ j v,0≤w j v) ∧ (∀ v,∑ j,w j v≤μ v) ∧
      (∀ j,|(n:ℝ)^s*(∑ v,w j v)-b j| < ε) ∧
      (∀ j,0 < b j → |(∑ v,w j v*centeredFraction p (F v))/(∑ v,w j v)-y j| < ε):=by
  let M:ℝ:=1+∑ j,b j
  have MP:0 < M:=by unfold M;have N:0≤∑ j,b j:=sum_nonneg fun j _=>bn j;linarith
  obtain ⟨r,rp,ru,rr,HR,PC,BC⟩:=persuasion_boundary_contract p (1-p) _ (2*s) b y x hx pos budget (ε/M) (div_pos ep MP)
  obtain ⟨I,inst,w,t,L,a,V,Y⟩:=persuasion_odd_region_strict_sufficient p hp hp1 s hs (fun j=>r*b j) y
    (fun j=>mul_nonneg rp.le (bn j)) (r • x) HR PC BC
  letI:Fintype I:=inst
  have Q:∀ᶠ n:ℕ in atTop,∀ j,0 < b j → 
    |(∑ v,persuasionRow s a w L n j v*centeredFraction p (biasedOrbitFact (biasedSignedFacts p s t n) v))/
      (∑ v,persuasionRow s a w L n j v)-y j| < ε:=by
    apply Filter.eventually_all.mpr
    intro j
    by_cases h:0 < b j
    · have H:=Y j (mul_pos rp h)
      filter_upwards [(Metric.tendsto_nhds.mp H) ε ep] with n N _
      simpa [Real.dist_eq] using N
    · exact Filter.Eventually.of_forall fun n H=>(h H).elim
  filter_upwards [V,Q] with n H K
  obtain ⟨mn,ms,B,wn,rows,Mass⟩:=H
  refine ⟨(SignedCenter s⊕I)×Equiv.Perm (Fin n),inferInstance,biasedOrbitMass (biasedSignedWeights s a w n),
    biasedOrbitFact (biasedSignedFacts p s t n),persuasionRow s a w L n,mn,ms,B,wn,rows,?_,K⟩
  intro j
  rw [Mass j]
  have N:0≤(1-r)*b j:=mul_nonneg (sub_nonneg.mpr ru.le) (bn j)
  have E:r*b j-b j= -((1-r)*b j):=by ring
  rw [E,abs_neg,abs_of_nonneg N]
  have K:b j≤M:=by
    have H:b j≤∑ k,b k:=single_le_sum (fun k _=>bn k) (mem_univ j)
    unfold M;linarith
  calc
    _≤(1-r)*M:=mul_le_mul_of_nonneg_left K (sub_nonneg.mpr ru.le)
    _<ε:= (lt_div_iff₀ MP).mp (by linarith)
#print axioms persuasion_odd_boundary_approximation
end
end DecisionDispatch
