import MathProofs.DecisionStoppingGeneralPayoffBound
namespace DecisionStoppingGeneralPayoff
noncomputable section
open Finset
def compatibilityWeight (c:ℕ→ℝ) (L:ℝ) (n i:ℕ):ℝ := dateWeight (fun j=>c j/L) n i

theorem compatibility_weight_nonneg (c:ℕ→ℝ) (L:ℝ) (HL:0<L) (CM:∀ i,c i≤c (i+1)) (n i:ℕ):
    0≤compatibilityWeight c L n i:=by
  exact dateWeight_nonneg _ (fun i=>div_le_div_of_nonneg_right (CM i) HL.le) n i

theorem compatibility_weight_sum (c:ℕ→ℝ) (L:ℝ) (C0:c 0=0) (n:ℕ):
    ∑ i∈range (n+1),compatibilityWeight c L n i=1:=by
  apply dateWeight_sum
  simp [C0]

/-- Weighted cost identity: a telescoping premium rather than the cost of the terminal date. -/
theorem compatibility_cost (c:ℕ→ℝ) (L:ℝ) (n:ℕ) (C0:c 0=0):
    (∑ i∈range (n+1),compatibilityWeight c L n i*c i)=
      ∑ i∈range n, max 0 (1-c (i+1)/L)*(c (i+1)-c i):=by
  rw [show (∑ i∈range (n+1),compatibilityWeight c L n i*c i)=
    DecisionStoppingTiming.Horizon.meanProfileBound c (fun j=>c j/L) n from (weighted_profile _ _ _).symm]
  unfold DecisionStoppingTiming.Horizon.meanProfileBound
  rw [sum_range_succ']
  simp [DecisionStoppingTiming.Horizon.revealTimeMass,C0]

/-- The premium splits into the cost-schedule term and the incompatibility
of least-favourable prefix laws. The hypothesis R bounds every policy's
worst-case value by the weighted experiment values. -/
theorem compatibility_premium {J:Type*} [Fintype J] [Nonempty J]
    (v:J→ℕ→ℝ) (r:ℕ→ℝ) (c:ℕ→ℝ) (L B R:ℝ) (n:ℕ)
    (HL:0<L) (CM:∀ i,c i≤c (i+1)) (C0:c 0=0)
    (LB:∀ j i,r i≤v j i)
    (Bnd:∀ i∈range (n+1),r i-c i≤B)
    (Rob:∀ j,R≤∑ i∈range (n+1),compatibilityWeight c L n i*v j i):
    let D:=Finset.univ.inf' Finset.univ_nonempty (fun j=>
      ∑ i∈range (n+1),compatibilityWeight c L n i*(v j i-r i))
    0≤D ∧ R-B≤(∑ i∈range n,max 0 (1-c (i+1)/L)*(c (i+1)-c i))+D:=by
  classical
  dsimp
  obtain ⟨j,_,HJ⟩:=Finset.exists_mem_eq_inf' (s:=Finset.univ) Finset.univ_nonempty
    (fun j=>∑ i∈range (n+1),compatibilityWeight c L n i*(v j i-r i))
  rw [HJ]
  constructor
  · exact sum_nonneg fun i _=>mul_nonneg (compatibility_weight_nonneg c L HL CM n i) (sub_nonneg.mpr (LB j i))
  · have T:=Rob j
    have E:(∑ i∈range (n+1),compatibilityWeight c L n i*(B+c i))=
        B+(∑ i∈range (n+1),compatibilityWeight c L n i*c i):=by
      simp_rw [mul_add,sum_add_distrib,←sum_mul,compatibility_weight_sum c L C0 n,one_mul]
    have H:(∑ i∈range (n+1),compatibilityWeight c L n i*r i)≤
        ∑ i∈range (n+1),compatibilityWeight c L n i*(B+c i):=by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (by linarith [Bnd i hi]) (compatibility_weight_nonneg c L HL CM n i)
    rw [E,compatibility_cost c L n C0] at H
    simp_rw [mul_sub,sum_sub_distrib] at H ⊢
    linarith

#print axioms compatibility_premium
#print axioms compatibility_cost
end
end DecisionStoppingGeneralPayoff
