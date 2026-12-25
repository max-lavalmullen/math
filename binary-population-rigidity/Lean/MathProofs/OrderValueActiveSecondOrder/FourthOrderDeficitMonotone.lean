import MathProofs.OrderValueActiveSecondOrder.FourthOrderProfileSlacks
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000

def FourthGlobalProfile.DeltaRank (W:FourthGlobalProfile)(r:ℕ):ℝ:=W.p*(r:ℝ)-W.V r

/-- Monotonicity of the crossing-prefix deficit. -/
theorem fourth_delta_rank_mono (W:FourthGlobalProfile)(HQ:W.valid)(r s:ℕ)(rs:r≤s)(st:s≤W.t):
    W.DeltaRank r≤W.DeltaRank s:=by
  obtain ⟨mp,tp,tm,peq,mono,veq,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=HQ
  have E:=veq s (st.trans tm)
  have R:=veq r ((rs.trans st).trans tm)
  rw [show s=r+(s-r) by omega,sum_range_add,Nat.add_sub_of_le rs,←R] at E
  have B:(∑ j∈range (s-r),W.inc (r+j))≤((s:ℝ)-(r:ℝ))*W.p:=by
    calc
      _≤∑ j∈range (s-r),W.p:=sum_le_sum fun j hj=>by rw [peq];exact mono (by have :=mem_range.mp hj;omega)
      _=_:=by rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_sub rs]
  unfold FourthGlobalProfile.DeltaRank
  linarith only [E,B]

/-- A nonincreasing deficit-increment sequence cannot hide substantial
additional deficit beyond an intermediate rank. -/
theorem fourth_delta_rank_amplify (W:FourthGlobalProfile)(HQ:W.valid)
    (k r:ℕ)(kr:k<r)(rt:r≤W.t)(f:ℝ)(fk:f≤W.DeltaRank k)
    (C:ℝ)(C1:1≤C)(Ct:((W.t-r:ℕ):ℝ)≤(C-1)*((r-k:ℕ):ℝ)):
    0≤W.DeltaRank W.t-f ∧ W.DeltaRank W.t-f≤C*(W.DeltaRank r-f):=by
  have MK:=fourth_delta_rank_mono W HQ k r kr.le rt
  have MT:=fourth_delta_rank_mono W HQ r W.t rt le_rfl
  obtain ⟨mp,tp,tm,peq,mono,veq,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=HQ
  let q:=W.p-W.inc (r-1)
  have q0:0≤q:=by dsimp [q];rw [peq];exact sub_nonneg.mpr (mono (by omega))
  have A:=veq r (rt.trans tm)
  have B:=veq k (kr.le.trans (rt.trans tm))
  have T:=veq W.t tm
  rw [show r=k+(r-k) by omega,sum_range_add,Nat.add_sub_of_le kr.le,←B] at A
  rw [show W.t=r+(W.t-r) by omega,sum_range_add,Nat.add_sub_of_le rt,←veq r (rt.trans tm)] at T
  have L:(∑ j∈range (r-k),W.inc (k+j))≤((r-k:ℕ):ℝ)*W.inc (r-1):=by
    calc
      _≤∑ j∈range (r-k),W.inc (r-1):=sum_le_sum fun j hj=>mono (by have :=mem_range.mp hj;omega)
      _=_:=by rw [sum_const,nsmul_eq_mul,card_range]
  have U:((W.t-r:ℕ):ℝ)*W.inc (r-1)≤∑ j∈range (W.t-r),W.inc (r+j):=by
    calc
      _=∑ j∈range (W.t-r),W.inc (r-1):=by rw [sum_const,nsmul_eq_mul,card_range]
      _≤_:=sum_le_sum fun j hj=>mono (by omega)
  have L1:((r-k:ℕ):ℝ)*q≤W.DeltaRank r-W.DeltaRank k:=by
    unfold FourthGlobalProfile.DeltaRank
    dsimp [q];rw [Nat.cast_sub kr.le] at L ⊢
    nlinarith only [A,L]
  have U1:W.DeltaRank W.t-W.DeltaRank r≤((W.t-r:ℕ):ℝ)*q:=by
    unfold FourthGlobalProfile.DeltaRank
    dsimp [q];rw [Nat.cast_sub rt] at U ⊢
    nlinarith only [T,U]
  have I:=mul_le_mul_of_nonneg_right Ct q0
  have C0:0≤C-1:=by linarith
  have II:=mul_le_mul_of_nonneg_left L1 C0
  have III:=mul_le_mul_of_nonneg_left (sub_nonneg.mpr fk) C0
  exact ⟨by linarith only [MT,MK,fk],by nlinarith only [U1,I,II,III]⟩

#print axioms fourth_delta_rank_mono
#print axioms fourth_delta_rank_amplify
end
end HeterogeneousSure
end OrderValue
