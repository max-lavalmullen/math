import MathProofs.DecisionDispatchPersuasionEvenRegion
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
theorem persuasion_even_boundary_approximation (p:ℝ) (hp:0 < p) (hp1:p<1)
    (s:ℕ) (hs:0 < s) (b y:J→ℝ) (bn:∀ j,0≤b j)
    (yl:∀ j,-p≤y j) (yu:∀ j,y j≤1-p)
    (pos:0<∑ j,b j*(y j)^(2*s))
    (budget:∑ j,b j*(y j)^(2*s)≤(s.factorial:ℝ)*(p*(1-p))^s)
    (ε:ℝ) (ep:0 < ε):
    ∀ᶠ n:ℕ in atTop, ∃ (Ω:Type) (_:Fintype Ω) (μ:Ω→ℝ) (F:Ω→Fin n→Bool)
      (w:J→Ω→ℝ),
      (∀ v,0≤μ v) ∧ (∑ v,μ v=1) ∧ biasedMarginal p μ F (2*s) ∧
      (∀ j v,0≤w j v) ∧ (∀ v,∑ j,w j v≤μ v) ∧
      (∀ j,|(n:ℝ)^s*(∑ v,w j v)-b j| < ε) ∧
      (∀ j,0 < b j → |(∑ v,w j v*centeredFraction p (F v))/(∑ v,w j v)-y j| < ε):=by
  let M:ℝ:=1+∑ j,b j
  have MP:0 < M:=by unfold M;have N:0≤∑ j,b j:=sum_nonneg fun j _=>bn j;linarith
  obtain ⟨r,rl,ru⟩:=exists_between (show max 0 (1-ε/M)<1 from max_lt (by norm_num) (by linarith [div_pos ep MP]))
  have rp:0<r:=(le_max_left _ _).trans_lt rl
  have rr:1-ε/M<r:=(le_max_right _ _).trans_lt rl
  have E:(∑ j,r*b j*(y j)^(2*s))=r*(∑ j,b j*(y j)^(2*s)):=by
    rw [mul_sum];apply sum_congr rfl;intro i _;ring
  have PC:0<∑ j,r*b j*(y j)^(2*s):=by rw [E];exact mul_pos rp pos
  have BC:(∑ j,r*b j*(y j)^(2*s))<(s.factorial:ℝ)*(p*(1-p))^s:=by
    rw [E]; exact (mul_lt_of_lt_one_left pos ru).trans_le budget
  obtain ⟨a,V,Y⟩:=persuasion_even_region_strict_sufficient p hp hp1 s hs (fun j=>r*b j) y
    (fun j=>mul_nonneg rp.le (bn j)) yl yu PC BC
  have Q:∀ᶠ n:ℕ in atTop,∀ j,0 < b j →
    |(∑ v,persuasionRow s a (fun j=>r*b j) some n j v*centeredFraction p
      (biasedOrbitFact (biasedSignedFacts p s y n) v))/(∑ v,persuasionRow s a (fun j=>r*b j) some n j v)-y j| < ε:=by
    apply Filter.eventually_all.mpr
    intro j
    by_cases h:0 < b j
    · have H:=Y j (mul_pos rp h)
      filter_upwards [(Metric.tendsto_nhds.mp H) ε ep] with n N _
      simpa [Real.dist_eq] using N
    · exact Filter.Eventually.of_forall fun n H=>(h H).elim
  filter_upwards [V,Q] with n H K
  obtain ⟨mn,ms,B,wn,rows,Mass⟩:=H
  refine ⟨(SignedCenter s⊕J)×Equiv.Perm (Fin n),inferInstance,
    biasedOrbitMass (biasedSignedWeights s a (fun j=>r*b j) n),
    biasedOrbitFact (biasedSignedFacts p s y n),persuasionRow s a (fun j=>r*b j) some n,mn,ms,B,wn,rows,?_,K⟩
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
#print axioms persuasion_even_boundary_approximation
end
end DecisionDispatch
