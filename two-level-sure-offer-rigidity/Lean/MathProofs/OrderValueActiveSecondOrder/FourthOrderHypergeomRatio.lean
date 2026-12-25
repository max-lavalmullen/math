import MathProofs.OrderValueActiveSecondOrder.FourthOrderMaxRatio
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000

/-- The error between sampling without replacement and with replacement
is proportional to the marked fraction, even when it is arbitrarily
small. This avoids division by a tiny hit probability in ratios. -/
theorem hypergeom_noHit_error (m l r:ℕ)(lm:l≤m)(rm:r<m)(mp:0<m):
    ((l:ℝ)/(m:ℝ))^r-noHitLow l m r≤
      (((m:ℝ)-(l:ℝ))/(m:ℝ))*(r:ℝ)^2/((m:ℝ)-(r:ℝ)):=by
  let k:ℝ:=(l:ℝ)/(m:ℝ)
  let p:ℝ:=1-k
  have mpR:0<(m:ℝ):=by exact_mod_cast mp
  have k0:0≤k:=by dsimp [k];positivity
  have k1:k≤1:=(div_le_one mpR).mpr (by exact_mod_cast lm)
  have p0:0≤p:=sub_nonneg.mpr k1
  have pe:p=((m:ℝ)-(l:ℝ))/(m:ℝ):=by dsimp [p,k];field_simp <;> ring
  rw [←pe]
  change k^r-noHitLow l m r≤p*(r:ℝ)^2/((m:ℝ)-(r:ℝ))
  induction r with
  |zero=>simp [noHitLow]
  |succ r ih=>
    have rr:r<m:=by omega
    have rrR:0<(m:ℝ)-(r:ℝ):=sub_pos.mpr (by exact_mod_cast rr)
    have rr1:0<(m:ℝ)-(r:ℝ)-1:=by
      have J:(r:ℝ)+1<m:=by exact_mod_cast rm
      linarith
    let H:=noHitLow l m r
    have H0:0≤H:=by dsimp [H,noHitLow];positivity
    have H1:H≤1:= (noHitLow_power_le l m r lm rr.le mp).trans (pow_le_one₀ k0 k1)
    have J:=chooseRatio_step m l r lm rr
    change ((m:ℝ)-(r:ℝ))*noHitLow l m (r+1)=((l:ℝ)-(r:ℝ))*H at J
    have E:noHitLow l m (r+1)=((l:ℝ)-(r:ℝ))/((m:ℝ)-(r:ℝ))*H:=by
      field_simp [rrR.ne'];linarith only [J]
    have F:k-((l:ℝ)-(r:ℝ))/((m:ℝ)-(r:ℝ))=p*(r:ℝ)/((m:ℝ)-(r:ℝ)):=by
      dsimp [p,k];field_simp [mpR.ne',rrR.ne'];ring
    have Diff:k^(r+1)-noHitLow l m (r+1)=k*(k^r-H)+(p*(r:ℝ)/((m:ℝ)-(r:ℝ)))*H:=by
      rw [E,pow_succ,←F];ring
    have IH:=ih rr
    have D0:0≤k^r-H:=sub_nonneg.mpr (noHitLow_power_le l m r lm rr.le mp)
    have K1:k*(k^r-H)≤k^r-H:=by simpa using mul_le_mul_of_nonneg_right k1 D0
    have K2:p*(r:ℝ)/((m:ℝ)-(r:ℝ))*H≤p*(r:ℝ)/((m:ℝ)-(r:ℝ)):=by simpa using mul_le_mul_of_nonneg_left H1 (by positivity)
    rw [Diff,Nat.cast_succ]
    calc
      _≤p*(r:ℝ)^2/((m:ℝ)-(r:ℝ))+p*(r:ℝ)/((m:ℝ)-(r:ℝ)):=add_le_add (K1.trans IH) K2
      _=p*((r:ℝ)^2+r)/((m:ℝ)-(r:ℝ)):=by ring
      _≤p*((r:ℝ)+1)^2/((m:ℝ)-(r:ℝ)):=by
        apply div_le_div_of_nonneg_right _ rrR.le
        apply mul_le_mul_of_nonneg_left _ p0
        nlinarith only [Nat.cast_nonneg (α:=ℝ) r]
      _≤p*((r:ℝ)+1)^2/((m:ℝ)-((r:ℝ)+1)):=by
        apply div_le_div_of_nonneg_left (by positivity) (by linarith)
        linarith

/-- The finite-population hit-ratio bound, with error independent of
the size of the marked fraction. In a mesoscopic rank j=O(w log w),
t=Theta(w^2), m=w^4, both errors are o(1/w). -/
theorem hypergeom_hit_ratio (m l t j n:ℕ)(lm:l<m)(tm:t≤m)(jm:j<m)(nt:2*n≤t)(np:0<n):
    let z:=((m:ℝ)-(l:ℝ))/(m:ℝ)
    let f:=1-noHitLow l m t
    let x:=z/f
    (1-noHitLow l m j)/f≤ iidHit x j+(j:ℝ)*((j:ℝ)-1)/(2*(n:ℝ)^2)+(j:ℝ)^2/((m:ℝ)-(j:ℝ)):=by
  dsimp only
  let z:=((m:ℝ)-(l:ℝ))/(m:ℝ)
  let f:=1-noHitLow l m t
  let x:=z/f
  have mp:0<m:=by omega
  have mpR:0<(m:ℝ):=by exact_mod_cast mp
  have z0:0<z:=div_pos (sub_pos.mpr (by exact_mod_cast lm)) mpR
  have z1:z≤1:=(div_le_one mpR).mpr (by linarith only [Nat.cast_nonneg (α:=ℝ) l])
  have K:1-z=(l:ℝ)/(m:ℝ):=by dsimp [z];field_simp <;> ring
  have K0:0≤1-z:=sub_nonneg.mpr z1
  have K1:1-z≤1:=sub_le_self _ z0.le
  have T:=noHitLow_power_le l m t lm.le tm mp
  rw [←K] at T
  have fl:iidHit z (2*n)≤f:=by
    unfold iidHit f
    have H:=pow_le_pow_of_le_one K0 K1 nt
    linarith only [T,H]
  have f1:f≤1:=sub_le_self _ (by unfold noHitLow;positivity)
  have fz:z≤f:=by
    apply le_trans _ fl
    unfold iidHit
    have H:=pow_le_pow_of_le_one K0 K1 (show 1≤2*n by omega)
    rw [pow_one] at H
    linarith
  have fp:0<f:=z0.trans_le fz
  have X1:x≤1:=(div_le_one fp).mpr fz
  have X0:0<x:=div_pos z0 fp
  have E:=iidHit_ratio_bound z z0 z1 n j np f fl f1
  dsimp only at E
  have P:=hypergeom_noHit_error m l j lm.le jm mp
  rw [←K] at P
  change (1-z)^j-noHitLow l m j≤z*(j:ℝ)^2/((m:ℝ)-(j:ℝ)) at P
  have F:((1-noHitLow l m j)/f-iidHit z j/f)≤x*(j:ℝ)^2/((m:ℝ)-(j:ℝ)):=by
    unfold iidHit x
    rw [←sub_div]
    have Q:(1-noHitLow l m j)-(1-(1-z)^j)=(1-z)^j-noHitLow l m j:=by ring
    rw [Q]
    calc
      _≤(z*(j:ℝ)^2/((m:ℝ)-(j:ℝ)))/f:=div_le_div_of_nonneg_right P fp.le
      _=_:=by ring
  have B:x*(j:ℝ)^2/((m:ℝ)-(j:ℝ))≤(j:ℝ)^2/((m:ℝ)-(j:ℝ)):=by
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr (by exact_mod_cast jm.le))
    simpa using mul_le_mul_of_nonneg_right X1 (sq_nonneg (j:ℝ))
  change (1-noHitLow l m j)/f≤_
  linarith only [F,B,E]

#print axioms hypergeom_noHit_error
#print axioms hypergeom_hit_ratio
end
end HeterogeneousSure
end OrderValue
