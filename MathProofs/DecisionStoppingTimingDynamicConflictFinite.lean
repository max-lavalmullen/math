import MathProofs.DecisionStoppingTimingDynamicConflictAggregate
namespace DecisionStoppingTiming.DynamicConflict
noncomputable section
open Finset
variable {ι:Type*}

theorem transport_upper (I:Finset ι) (a x z w:ι→ℝ) (c h:ℝ)
    (A:∀ i∈I,0≤a i) (X:∀ i∈I,0≤x i)
    (Z:∀ i∈I,0≤z i ∧ z i≤a i) (W:∀ i∈I,0≤w i ∧ w i≤a i)
    (TOT:∑ i∈I,(a i+x i)=1) (BAL:∑ i∈I,z i=∑ i∈I,w i)
    (D:∀ i∈I,w i<z i→x i≤w i)
    (R:∀ i∈I,z i<w i→w i≤min (a i) (x i))
    (C:0≤c) (H:0≤h):
    ∑ i∈I,localGap (a i) (x i) c h (z i) (w i)≤(3-2*Real.sqrt 2)/8:=by
  by_cases HS:h≤1/2
  · let s (i:ι):=transferStats (a i) (x i) c h (z i) (w i)
    have P(i:ι)(hi:i∈I):=transferStats_spec (a i) (x i) c h (z i) (w i) (A i hi) (X i hi) C ⟨H,HS⟩ (Z i hi) (W i hi) (D i hi) (R i hi)
    let g:=∑ i∈I,localGap (a i) (x i) c h (z i) (w i)
    let m:=∑ i∈I,(s i).m
    let xx:=∑ i∈I,(s i).x
    let d:=∑ i∈I,(s i).d
    let r:=∑ i∈I,(s i).r0
    let ra:=∑ i∈I,(s i).ra
    let nn:=∑ i∈I,(s i).n
    let p:=∑ i∈I,(s i).p
    have MN:0≤m:=sum_nonneg fun i hi=>(P i hi).1
    have XX:0≤xx:=sum_nonneg fun i hi=>(P i hi).2.1
    have DD:0≤d:=sum_nonneg fun i hi=>(P i hi).2.2.1
    have RR:0≤r:=sum_nonneg fun i hi=>(P i hi).2.2.2.1
    have NN:0≤nn:=sum_nonneg fun i hi=>(P i hi).2.2.2.2.2.1
    have CAP:2*xx+d≤m:=by
      have J:=sum_le_sum (fun i hi=>(P i hi).2.2.2.2.2.2.1)
      dsimp [m,xx,d,s] at *
      simpa only [sum_add_distrib,←mul_sum] using J
    have MT:m+nn≤1:=by
      have J:=sum_le_sum (fun i hi=>(P i hi).2.2.2.2.2.2.2.1)
      dsimp [m,nn,s] at *
      simpa only [sum_add_distrib,←TOT] using J
    have PB:p-ra-r=0:=by
      have J:=sum_congr rfl (fun i hi=>(P i hi).2.2.2.2.2.2.2.2.1)
      simp only [sum_sub_distrib,BAL,sub_self] at J
      exact J
    have DP:d≤p:=sum_le_sum (fun i hi=>(P i hi).2.2.2.2.2.2.2.2.2.1)
    have L1:g≤h*d-h*ra:=by
      have J:=sum_le_sum (fun i hi=>(P i hi).2.2.2.2.2.2.2.2.2.2.1)
      simpa only [sum_sub_distrib,←mul_sum] using J
    have L2:g≤(1-2*h)*xx-c*m:=by
      have J:=sum_le_sum (fun i hi=>(P i hi).2.2.2.2.2.2.2.2.2.2.2.1)
      simpa only [sum_sub_distrib,←mul_sum] using J
    have L3:g≤h*p-h*ra-r+c*nn:=by
      have J:=sum_le_sum (fun i hi=>(P i hi).2.2.2.2.2.2.2.2.2.2.2.2)
      simpa only [sum_add_distrib,sum_sub_distrib,←mul_sum] using J
    have RAN:0≤ra:=sum_nonneg fun i hi=>(P i hi).2.2.2.2.1
    have G0:g≤h*d:=by nlinarith only [L1,mul_nonneg H RAN]
    have G1:g≤h*r:=by
      have E:=mul_le_mul_of_nonneg_left DP H
      nlinarith only [L1,PB,E,congrArg (fun q:ℝ=>h*q) PB]
    have G3:(1-h)*r+g≤c*nn:=by nlinarith only [L3,congrArg (fun q:ℝ=>h*q) PB]
    exact aggregate_algebra g m xx d r nn c h ⟨MN,by linarith⟩ XX DD RR ⟨NN,MT⟩ C ⟨H,HS⟩ CAP G0 G1 L2 G3
  · have U:∀ i∈I,localGap (a i) (x i) c h (z i) (w i)≤0:=by
      intro i hi
      by_cases L:w i<z i
      · have P:=D i hi L
        have AX:=P.trans (L.le.trans (Z i hi).2)
        have CM:=mul_nonneg C (add_nonneg (A i hi) (X i hi))
        unfold localGap
        rw [gen_donor _ _ _ _ _ AX,row_ge _ _ _ _ _ P CM]
        have V:(1-h)*x i-h*w i-c*(a i+x i)≤0:=by
          nlinarith only [mul_nonpos_of_nonpos_of_nonneg (show 1-2*h≤0 by linarith) (X i hi),mul_nonneg H (sub_nonneg.mpr P),CM]
        rw [max_eq_left V]
        linarith [gen_nonneg (a i) (x i) c h (z i)]
      · unfold localGap
        linarith [gen_antitone (a i) (x i) c h H (le_of_not_gt L)]
    have B:=sum_nonpos U
    have Q:0≤(3-2*Real.sqrt 2)/8:=by
      have E:Real.sqrt 2 ^ 2=2:=Real.sq_sqrt (by norm_num)
      nlinarith [sq_nonneg (Real.sqrt 2-1)]
    exact B.trans Q

end
end DecisionStoppingTiming.DynamicConflict
