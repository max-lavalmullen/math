import MathProofs.OrderValueActiveSecondOrder.FourthOrderExponentialRank
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

/-- Two moments of a bounded no-hit profile certify concentration of its
underlying layer weights at the target value. -/
theorem weighted_noHit_variance_bound {ι:Type*} [DecidableEq ι]
    (U:Finset ι)(w x:ι→ℝ)(c ε:ℝ)(ep:0<ε)
    (w0:∀ i∈U,0≤w i)(w1:∑ i∈U,w i=1):
    (∑ i∈U.filter (fun i=>ε≤|x i-c|),w i)*ε^2 ≤
      (∑ i∈U,w i*(x i)^2)-2*c*(∑ i∈U,w i*x i)+c^2:=by
  classical
  calc
    _ = ∑ i∈U.filter (fun i=>ε≤|x i-c|),w i*ε^2:=by rw [sum_mul]
    _ ≤ ∑ i∈U.filter (fun i=>ε≤|x i-c|),w i*(x i-c)^2:=by
      apply sum_le_sum
      intro i hi
      obtain ⟨hU,hε⟩:=mem_filter.mp hi
      apply mul_le_mul_of_nonneg_left _ (w0 i hU)
      have V:ε^2≤(x i-c)^2:=sq_le_sq.mpr (by simpa only [abs_of_pos ep] using hε)
      exact V
    _ ≤ ∑ i∈U,w i*(x i-c)^2:=by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro i hi _
      exact mul_nonneg (w0 i hi) (sq_nonneg _)
    _ = ∑ i∈U,(w i*(x i)^2-2*c*(w i*x i)+c^2*w i):=by
      apply sum_congr rfl
      intro i hi
      ring
    _ = _:=by
      rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,w1,mul_one]


/-- Mean absolute layer deviation controlled by the signed mean and a
single lower-tail mass, requiring only nonnegative marks. -/
theorem weighted_layer_L1_bound {ι:Type*} [DecidableEq ι]
    (U:Finset ι)(w x:ι→ℝ)(c ε:ℝ)(c0:0≤c)(e0:0≤ε)
    (w0:∀ i∈U,0≤w i)(w1:∑ i∈U,w i=1)(x0:∀ i∈U,0≤x i):
    (∑ i∈U,w i*|x i-c|) ≤
      (∑ i∈U,w i*x i)-c+2*ε+
        2*c*(∑ i∈U.filter (fun i=>x i<c-ε),w i):=by
  classical
  have E:∀ i∈U, |x i-c| ≤ x i-c+2*ε+2*c*(if x i<c-ε then 1 else 0):=by
    intro i hi
    by_cases h:x i<c-ε
    · rw [if_pos h,abs_of_nonpos (by linarith)]
      linarith only [x0 i hi,e0]
    · rw [if_neg h]
      push_neg at h
      rw [abs_le]
      constructor <;> linarith
  have J:=sum_le_sum (fun i hi=>mul_le_mul_of_nonneg_left (E i hi) (w0 i hi))
  -- Normalize the pointwise upper bound by the exact weight sum.
  have K:(∑ i∈U,w i*(x i-c+2*ε+2*c*(if x i<c-ε then 1 else 0))) =
      (∑ i∈U,w i*x i)-c+2*ε+2*c*(∑ i∈U.filter (fun i=>x i<c-ε),w i):=by
    calc
      _ = ∑ i∈U,(w i*x i-c*w i+2*ε*w i+2*c*(if x i<c-ε then w i else 0)):=by
        apply sum_congr rfl
        intro i hi
        split_ifs <;> ring
      _ = _:=by
        rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum,w1]
        rw [sum_filter]
        ring

  exact J.trans_eq K
#print axioms weighted_noHit_variance_bound
#print axioms weighted_layer_L1_bound
end
end HeterogeneousSure
end OrderValue
