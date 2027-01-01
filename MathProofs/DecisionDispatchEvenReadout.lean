import MathProofs.DecisionDispatchParityReadout
import MathProofs.DecisionDispatchParityReflection
import MathProofs.DecisionDispatchBaselineDegree
namespace DecisionDispatch
open Finset
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
theorem fact_magnitude_bounds (x:J→Bool):0≤factMagnitude x ∧ factMagnitude x ≤ (Fintype.card J:ℝ) := by
  unfold factMagnitude
  refine ⟨abs_nonneg _,?_⟩
  calc
    _ ≤ ∑ i,|bitSign (x i)|:=abs_sum_le_sum_abs _ _
    _ = _ := by
      have H(i:J):|bitSign (x i)|=1:=by cases b:x i <;> norm_num [bitSign,b]
      simp [H]
/-- The top coefficient is exactly the alternating active tail after the
quadratic baseline has been eliminated by Walsh orthogonality. -/
theorem even_top_coefficient_tail (m L:ℕ) (r d:ℝ) (hn:Fintype.card J=2*m) (hm:2 ≤ m)
    (hr:0≤r) (hd:0≤d) (mass:d+(2*m:ℕ)*r=1) (hL:L < m)
    (inside:∀ j,0<j→j ≤ L →0 ≤ 1-2*d-2*r*(j:ℝ))
    (outside:∀ j,L<j→j < m →1-2*d-2*r*(j:ℝ)≤0):
    walshCoeff (factScore (J:=J) r d) univ=
      (4/(2*m:ℕ)*altTail (2*m) L r d)/(2:ℝ)^(2*m) := by
  let g:ℝ→ℝ:=fun k=>((Fintype.card J:ℝ)-k)*max (r*k-d) 0/(Fintype.card J:ℝ)
  have P:0<(Fintype.card J:ℝ):=by exact_mod_cast (show 0<Fintype.card J by omega)
  have M:d+(Fintype.card J:ℝ)*r=1:=by rw [hn];exact mass
  have G(x:J→Bool):factScore r d x=(d+r*factSquare x/(Fintype.card J:ℝ))+g (factMagnitude x):=by
    exact slice_excess _ r d _ P hr hd (fact_magnitude_bounds x).1 (fact_magnitude_bounds x).2 M
  have Q:walshCoeff (factScore (J:=J) r d) univ =
      walshCoeff (fun x:J→Bool=>d+r*factSquare x/(Fintype.card J:ℝ)) univ+
       walshCoeff (fun x:J→Bool=>g (factMagnitude x)) univ:=by
    unfold walshCoeff
    simp_rw [G,add_mul,sum_add_distrib,add_div]
  rw [Q,quadratic_baseline_high_zero r d univ (by simp;omega),zero_add,parity_coefficient_radial]
  rw [hn]
  unfold g
  rw [hn]
  have E:(∑ j∈range (2*m+1),(Nat.choose (2*m) j:ℝ)*((-1:ℝ)^j * ((((2*m:ℕ):ℝ)-|((2*m:ℕ):ℝ)-2*(j:ℝ)|)*
      max (r*(|((2*m:ℕ):ℝ)-2*(j:ℝ)|)-d) 0/(2*m:ℕ))))=
      ∑ j∈range (2*m+1),parityExcess (2*m) r d j:=by
    apply sum_congr rfl;intro j _;unfold parityExcess;ring
  rw [E,parity_excess_active_sum m L r d (by omega) hd mass hL inside outside]
#print axioms fact_magnitude_bounds
#print axioms even_top_coefficient_tail
end
end DecisionDispatch
