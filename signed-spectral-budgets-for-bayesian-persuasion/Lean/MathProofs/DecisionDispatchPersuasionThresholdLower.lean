import MathProofs.DecisionDispatchPersuasionThresholdPerturb
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
/-- Actual strict outward-obedient recommendations at all sufficiently
large horizons, with exact target scaled masses. Opposite and heterogeneous
thresholds may be imposed simultaneously. -/
theorem persuasion_threshold_strict_sufficient (p:ℝ) (hp:0 < p) (hp1:p<1)
    (s:ℕ) (hs:0 < s) (b y:J→ℝ) (bp:∀ j,0 < b j)
    (yl:∀ j,-p<y j) (yu:∀ j,y j<1-p) (yn:∀ j,y j≠0)
    (x:ℝ×ℝ) (hx:x∈persuasionJoint p (1-p) (2*s) b y)
    (pos:0 < x.2+persuasionResidual p (1-p) x.1)
    (budget:x.2+persuasionResidual p (1-p) x.1<(s.factorial:ℝ)*(p*(1-p))^s):
    ∀ᶠ n:ℕ in atTop, ∃ (Ω:Type) (_:Fintype Ω) (μ:Ω→ℝ) (F:Ω→Fin n→Bool)
      (w:J→Ω→ℝ),
      (∀ v,0≤μ v) ∧ (∑ v,μ v=1) ∧ biasedMarginal p μ F (2*s+1) ∧
      (∀ j v,0≤w j v) ∧ (∀ v,∑ j,w j v≤μ v) ∧
      (∀ j,(n:ℝ)^s*(∑ v,w j v)=b j) ∧
      (∀ j,0 < y j*((∑ v,w j v*centeredFraction p (F v))/(∑ v,w j v)-y j)):=by
  obtain ⟨y',x',X,O,P,C⟩:=persuasion_threshold_strict_perturb p (1-p) _ hp (sub_pos.mpr hp1) (2*s) b y x hx yl yu yn pos budget
  obtain ⟨I,inst,w,t,L,a,V,Y⟩:=persuasion_odd_region_strict_sufficient p hp hp1 s hs b y' (fun j=>(bp j).le) x' X P C
  letI:Fintype I:=inst
  have Q:∀ᶠ n:ℕ in atTop,∀ j,0 < y j*((∑ v,persuasionRow s a w L n j v*centeredFraction p (biasedOrbitFact (biasedSignedFacts p s t n) v))/
    (∑ v,persuasionRow s a w L n j v)-y j):=by
    apply Filter.eventually_all.mpr
    intro j
    have H:=((Y j (bp j)).sub_const (y j)).const_mul (y j)
    exact (tendsto_const_nhds (x:=(0:ℝ))).eventually_lt H (O j)
  filter_upwards [V,Q] with n H K
  obtain ⟨mn,ms,B,wn,rows,Mass⟩:=H
  exact ⟨(SignedCenter s⊕I)×Equiv.Perm (Fin n),inferInstance,biasedOrbitMass (biasedSignedWeights s a w n),
    biasedOrbitFact (biasedSignedFacts p s t n),persuasionRow s a w L n,mn,ms,B,wn,rows,Mass,K⟩
#print axioms persuasion_threshold_strict_sufficient
end
end DecisionDispatch
