import MathProofs.DecisionDispatchBiasedTailDual
namespace DecisionDispatch
open Finset
noncomputable section
variable {I J:Type} [Fintype I] [Fintype J]
/-- Every finite balanced law, restricted to its negative and positive
atoms, splits explicitly into two-atom zero-mean laws. The coefficient
(w_i v_j)(y_j-x_i)/M is the total mass of each balanced pair. -/
theorem biased_pair_mixture (x w:I → ℝ) (y v:J → ℝ) (M:ℝ)
    (hx:∀ i,x i<0) (hy:∀ j,0<y j) (hw:∀ i,0 ≤ w i) (hv:∀ j,0 ≤ v j)
    (hp:0<M) (hm:∑ i,w i*(-x i)=M) (hn:∑ j,v j*y j=M):
    (∀ i j,0 ≤ w i*v j*(y j-x i)/M)∧
    (∑ i,∑ j,w i*v j*(y j-x i)/M)=(∑ i,w i)+(∑ j,v j)∧
    (∀ g:ℝ → ℝ,
      (∑ i,∑ j,(w i*v j*(y j-x i)/M)*((y j*g (x i)-x i*g (y j))/(y j-x i)))=
      (∑ i,w i*g (x i))+(∑ j,v j*g (y j))):=by
  have P (i:I) (j:J):0<y j-x i:=sub_pos.mpr ((hx i).trans (hy j))
  have mix (g:ℝ → ℝ):
      (∑ i,∑ j,(w i*v j*(y j*g (x i)-x i*g (y j))/M))=
      (∑ i,w i*g (x i))+(∑ j,v j*g (y j)):=by
    calc
      _=(∑ i,∑ j,((w i*g (x i))*(v j*y j)+(w i*(-x i))*(v j*g (y j))))/M:=by
        rw [sum_div]
        apply sum_congr rfl;intro i _
        rw [sum_div]
        apply sum_congr rfl;intro j _
        ring
      _=((∑ i,w i*g (x i))*M+M*(∑ j,v j*g (y j)))/M:=by
        have E (i:I) : (∑ j,((w i*g (x i))*(v j*y j)+(w i*(-x i))*(v j*g (y j))))=
            (w i*g (x i))*M+(w i*(-x i))*(∑ j,v j*g (y j)) := by
          rw [sum_add_distrib,←mul_sum,←mul_sum,hn]
        simp_rw [E]
        rw [sum_add_distrib,←sum_mul,←sum_mul,hm]
      _=_:=by field_simp [hp.ne'];ring
  refine ⟨fun i j=>div_nonneg (mul_nonneg (mul_nonneg (hw i) (hv j)) (P i j).le) hp.le,?_,?_⟩
  · simpa using mix (fun _=>1)
  · intro g
    rw [←mix g]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    field_simp [(P i j).ne',hp.ne']
    ring
#print axioms biased_pair_mixture
end
end DecisionDispatch
