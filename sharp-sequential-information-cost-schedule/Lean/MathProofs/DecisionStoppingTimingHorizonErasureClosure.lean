import MathProofs.DecisionStoppingTimingHorizonErasureLaw
namespace DecisionStoppingTiming.Horizon
open Finset
noncomputable section

/-- Removing null trajectories leaves all state-conditional marginals unchanged. -/
theorem erasure_restrict_support {Ω:Type*} [Fintype Ω] (r:ℕ→ℝ)
    (μ:Ω→ℝ) (P:∀ x,0≤μ x) (Mass:∑ x,μ x=1)
    (signal:ℕ→Ω→Fin 3) (truth:Ω→Fin 2) (J:ErasureJoint r μ signal truth):
    (∑ x:{y:Ω // 0<μ y},μ x.val)=1 ∧
    ErasureJoint r (fun x:{y:Ω // 0<μ y}=>μ x.val)
      (fun k x=>signal k x.val) (fun x=>truth x.val):=by
  refine ⟨?_,?_⟩
  · rw [positive_support_sum μ μ P (fun _ H=>H),Mass]
  · intro k s v
    have E:=positive_support_sum μ (fun x=>if truth x=s ∧ signal k x=v then μ x else 0) P
      (fun x Z=>by simp [Z])
    exact E.trans (J k s v)

/-- The sharp cost-schedule witness marginals have a positive-support
joint realization for every monotone schedule and cutoff. -/
theorem erasure_vector_nonempty (d:ℕ→ℝ) (m:ℕ) (D0:d 0=0)
    (DM:Monotone d) (U:d m≤1):
    let r:=revealCurve d m
    let μ:=nestedMass r m
    let Ω:={x:Fin 2×Fin (m+1) // 0<μ x}
    (∀ x:Ω,0<μ x.val) ∧ (∑ x:Ω,μ x.val)=1 ∧
      ErasureJoint r (fun x:Ω=>μ x.val)
        (fun k x=>nestedSignal m k x.val) (fun x=>x.val.1):=by
  let r:=revealCurve d m
  have Terminal:r m=1:=revealCurve_terminal d m
  have Constant:∀ k,r (min k m)=r k:=by
    intro k;unfold r revealCurve;rw [min_assoc,min_self]
  have MON:Monotone r:=by
    intro i j H
    unfold r revealCurve
    exact add_le_add_left (DM (min_le_min_right m H)) _
  have P:∀ x,0≤nestedMass r m x:=nested_erasure_nonneg r m
    (revealCurve_bounds d m D0 DM U 0).1 MON
  have J:=nested_erasure_joint r m Terminal Constant
  have T:=nested_erasure_total r m Terminal
  obtain ⟨T',J'⟩:=erasure_restrict_support r (nestedMass r m) P T (nestedSignal m) (fun x=>x.1) J
  exact ⟨fun x=>x.property,T',J'⟩

/-- Restrict any competing joint law to positive support. The first-reveal
policy then has precisely the same cost and payoff as on the original law. -/
theorem erasure_vector_sharp_all_laws {Ω:Type*} [Fintype Ω] (d:ℕ→ℝ) (m n:ℕ)
    (M:m≤n) (D0:d 0=0) (DM:∀ k,d k≤d (k+1)) (U:d m≤1)
    (cut:∀ k,m < k →k≤n→1≤d k) (μ:Ω→ℝ) (P:∀ x,0≤μ x) (Mass:∑ x,μ x=1)
    (signal:ℕ→Ω→Fin 3) (truth:Ω→Fin 2) (J:ErasureJoint (revealCurve d m) μ signal truth):
    let Ω':={x:Ω // 0<μ x}
    ∃ τ:Ω'→ℕ,(∀ x,τ x ≤ m) ∧
      (∀ k x y,(∀ i≤k,signal i x.val=signal i y.val)→(τ x≤k↔τ y≤k)) ∧
      (∀ x,(signal (τ x) x.val).val=(truth x.val).val) ∧
      (1:ℝ)-(∑ k ∈ range (m+1),d k/2*(∑ x:Ω',if τ x=k then μ x.val else 0))-
        (1-d m/2)≥costVectorBound d n/2:=by
  obtain ⟨T,J'⟩:=erasure_restrict_support _ μ P Mass signal truth J
  exact erasure_vector_sharp d m n M D0 DM U cut (fun x:{y:Ω // 0<μ y}=>μ x.val)
    (fun x=>x.property) T (fun k x=>signal k x.val) (fun x=>truth x.val) J'

#print axioms erasure_restrict_support
#print axioms erasure_vector_nonempty
#print axioms erasure_vector_sharp_all_laws
end
end DecisionStoppingTiming.Horizon
