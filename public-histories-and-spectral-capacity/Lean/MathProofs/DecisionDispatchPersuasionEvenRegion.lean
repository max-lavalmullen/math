import MathProofs.DecisionDispatchPersuasionParityOperationalUpper
import MathProofs.DecisionDispatchPersuasionOperational
import MathProofs.DecisionDispatchPersuasionSignalValidity
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {J:Type} [Fintype J]
/-- The even-power supporting tangent is global, including both sides. -/
theorem persuasion_even_tangent (s:ℕ) (x y:ℝ):
    ((2*s:ℕ):ℝ)*y^(2*s-1)*(x-y)+y^(2*s)≤x^(2*s):=by
  have C:ConvexOn ℝ Set.univ (fun z:ℝ=>z^(2*s)):=(show Even (2*s) from ⟨s,by omega⟩).convexOn_pow
  have D:HasDerivAt (fun z:ℝ=>z^(2*s)) (((2*s:ℕ):ℝ)*y^(2*s-1)) y:=by
    simpa using (hasDerivAt_pow (2*s) y)
  rcases lt_trichotomy x y with h|h|h
  · have L:=C.slope_le_of_hasDerivAt (Set.mem_univ x) (Set.mem_univ y) h D
    rw [slope_def_field] at L
    have E:0<y-x:=sub_pos.mpr h
    have Q: y^(2*s)-x^(2*s)≤(((2*s:ℕ):ℝ)*y^(2*s-1))*(y-x):=(div_le_iff₀ E).mp L
    linarith
  · rw [h,sub_self,mul_zero,zero_add]
  · have L:=C.le_slope_of_hasDerivAt (Set.mem_univ y) (Set.mem_univ x) h D
    rw [slope_def_field] at L
    have E:0<x-y:=sub_pos.mpr h
    have Q:= (le_div_iff₀ E).mp L
    linarith

/-- Exact necessary even budget for all finite posterior demands. -/
theorem persuasion_even_region_necessary (p:ℝ) (hp:0 < p) (hp1:p<1) (s:ℕ)
    (b y:J→ℝ) (bn:∀ j,0≤b j)
    (Ω:ℕ→Type) [∀ n,Fintype (Ω n)]
    (μ:∀ n,Ω n→ℝ) (F:∀ n,Ω n→Fin n→Bool) (w:∀ n,J→Ω n→ℝ) (q:ℕ→J→ℝ)
    (valid:∀ᶠ n:ℕ in atTop,
      (∀ i,0≤μ n i) ∧ (∑ i,μ n i=1) ∧
      biasedMarginal p (μ n) (F n) (2*(s+1)) ∧
      (∀ j i,0≤w n j i) ∧ (∀ i,∑ j,w n j i≤μ n i) ∧
      (∀ j,q n j*(∑ i,w n j i)=∑ i,w n j i*centeredFraction p (F n i)))
    (bm:∀ j,Tendsto (fun n:ℕ=>(n:ℝ)^(s+1)*(∑ i,w n j i)) atTop (𝓝 (b j)))
    (ym:∀ j,Tendsto (fun n=>q n j) atTop (𝓝 (y j))):
    (∑ j,b j*(y j)^(2*(s+1)))≤((s+1).factorial:ℝ)*(p*(1-p))^(s+1):=by
  let A(j:J):ℝ:=((2*(s+1):ℕ):ℝ)*(y j)^(2*(s+1)-1)
  let D(j:J):ℝ:=(y j)^(2*(s+1))-A j*y j
  have dom:∀ j t,-p≤t → t≤1-p → A j*t+D j≤t^(2*(s+1))*(1+0*t):=by
    intro j t _ _
    have H:=persuasion_even_tangent (s+1) t (y j)
    unfold A D
    simpa only [zero_mul,add_zero,mul_one] using (show (((2*(s+1):ℕ):ℝ)*(y j)^(2*(s+1)-1))*t+
      ((y j)^(2*(s+1))-((2*(s+1):ℕ):ℝ)*(y j)^(2*(s+1)-1)*y j)≤_ by linarith)
  have H:=persuasion_parity_operational_upper p hp hp1 s false 0 (fun _=>rfl)
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr hp1.le)) (by positivity) A D b y bn dom Ω μ F w q
    (by simpa using valid) bm ym
  simpa [A,D] using H

/-- Revealing only labelled target atoms attains every positive strict
even budget, with no odd balance restriction. -/
theorem persuasion_even_region_strict_sufficient [DecidableEq J] (p:ℝ) (hp:0 < p) (hp1:p<1)
    (s:ℕ) (hs:0 < s) (b y:J→ℝ) (bn:∀ j,0≤b j)
    (yl:∀ j,-p≤y j) (yu:∀ j,y j≤1-p)
    (pos:0<∑ j,b j*(y j)^(2*s))
    (budget:∑ j,b j*(y j)^(2*s)<(s.factorial:ℝ)*(p*(1-p))^s):
    ∃ a:ℕ→SignedCenter s→ℝ,
      (∀ᶠ n:ℕ in atTop,
        (∀ v:(SignedCenter s⊕J)×Equiv.Perm (Fin n),0≤biasedOrbitMass (biasedSignedWeights s a b n) v)∧
        (∑ v:(SignedCenter s⊕J)×Equiv.Perm (Fin n),biasedOrbitMass (biasedSignedWeights s a b n) v=1)∧
        biasedMarginal p (biasedOrbitMass (J:=Fin n) (biasedSignedWeights s a b n))
          (biasedOrbitFact (biasedSignedFacts p s y n)) (2*s) ∧
        (∀ j v,0≤persuasionRow s a b some n j v) ∧
        (∀ v,∑ j,persuasionRow s a b some n j v≤biasedOrbitMass (biasedSignedWeights s a b n) v) ∧
        (∀ j,(n:ℝ)^s*(∑ v,persuasionRow s a b some n j v)=b j)) ∧
      (∀ j,0 < b j → Tendsto (fun n:ℕ=>
          (∑ v,persuasionRow s a b some n j v*centeredFraction p
            (biasedOrbitFact (biasedSignedFacts p s y n) v))/
          (∑ v,persuasionRow s a b some n j v)) atTop (𝓝 (y j))):=by
  have WM(j:J):persuasionRareMass b some j=b j:=by
    unfold persuasionRareMass
    simp [mul_ite]
  have MY(j:J):∑ i,b i*(if some i=some j then 1 else 0)*y i=b j*y j:=by
    simp [mul_ite,ite_mul]
  obtain ⟨a,V,M,Y⟩:=persuasion_joint_operational_realization p hp hp1 s hs false b y bn yl yu
    (by simp) pos budget some
  refine ⟨a,?_,?_⟩
  · filter_upwards [V,M] with n H Z
    obtain ⟨N,S,B⟩:=H
    refine ⟨N,S,by simpa using B,?_,?_,?_⟩
    · intro j v;exact (persuasion_row_partition s n a b some v (N v)).1 j
    · intro v;exact (persuasion_row_partition s n a b some v (N v)).2
    · intro j;rw [Z j,WM j]
  · intro j hj
    have Q:=Y j (by rw [WM j];exact hj)
    have H:persuasionRareMean b y some j=y j:=by
      unfold persuasionRareMean;rw [MY j,WM j];exact mul_div_cancel_left₀ _ (ne_of_gt hj)
    rwa [H] at Q
#print axioms persuasion_even_tangent
#print axioms persuasion_even_region_necessary
#print axioms persuasion_even_region_strict_sufficient
end
end DecisionDispatch
