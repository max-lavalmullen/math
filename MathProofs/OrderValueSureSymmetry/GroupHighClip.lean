import MathProofs.OrderValueSureSymmetry.GroupGapAverage
import MathProofs.OrderValueSureSymmetry.GroupReciprocalConcentration
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {α:Type*}[DecidableEq α]

theorem positive_part_lipschitz (x y:ℝ):|max 0 x-max 0 y|≤|x-y|:=by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · rw [max_eq_right hx,max_eq_right hy]
  · rw [max_eq_right hx,max_eq_left hy,sub_zero,abs_of_nonneg hx,abs_of_nonneg (by linarith : 0≤x-y)]
    linarith
  · rw [max_eq_left hx,max_eq_right hy,zero_sub,abs_neg,abs_of_nonneg hy,abs_of_nonpos (by linarith : x-y≤0)]
    linarith
  · rw [max_eq_left hx,max_eq_left hy,sub_self,abs_zero];exact abs_nonneg _

/-- Replace the random reciprocal in the high-rank clipping correction
by its deterministic mean-count approximation, with an explicit L1 error. -/
theorem high_clip_point (q r t x μ:ℝ)(q0:0≤q)(rp:0<r)(tp:0<t)(x0:0≤x)(mp:0<μ):
    |(q-(1/t)*x/r)-min ((r+1)*q*(1/t)*x/(x+1)) (q-(1/t)*x/r)-
      max 0 (q*(r+1)/(t*μ)-q*(r+1-t)/t)|≤
      q*(r+1)/(t*μ)*|μ/(x+1)-1|+x/(t*r):=by
  let C:ℝ:=q-(1/t)*x/r
  let V:ℝ:=(r+1)*q*(1/t)*x/(x+1)
  let A:ℝ:=q*(r+1)/(t*μ)
  let D:ℝ:=q*(r+1-t)/t
  have K:C-min V C=max 0 (C-V):=by
    rcases le_total V C with H|H
    · rw [min_eq_left H,max_eq_right (sub_nonneg.mpr H)]
    · rw [min_eq_right H,max_eq_left (sub_nonpos.mpr H),sub_self]
  change |C-min V C-max 0 (A-D)|≤A*|μ/(x+1)-1|+x/(t*r)
  rw [K]
  apply (positive_part_lipschitz _ _).trans
  have E:C-V-(A-D)=A*(μ/(x+1)-1)-x/(t*r):=by
    dsimp [C,V,A,D];field_simp;ring
  rw [E]
  calc
    _≤|A*(μ/(x+1)-1)|+|x/(t*r)|:=abs_sub _ _
    _=_:=by rw [abs_mul,abs_of_nonneg (show 0≤A by dsimp [A];positivity),abs_of_nonneg (by positivity : 0≤x/(t*r))]

theorem high_clip_avg_error (U:Finset α)(p:α→Prop)[DecidablePred p]
    (q:ℝ)(q0:0≤q)(r t:ℕ)(rp:0<r)(tp:0<t)(hr:r≤U.card)(ε:ℝ)(ep:0<ε):
    let μ:ℝ:=(r:ℝ)*(groupCount p U:ℝ)/(U.card:ℝ)+1
    let B:ℝ:=μ*((U.card:ℝ)+1)/(((groupCount p U:ℝ)+1)*((r:ℝ)+1))
    let A:ℝ:=q*((r:ℝ)+1)/((t:ℝ)*μ)
    |subsetAvg U r (fun T=>q-(1/(t:ℝ))*(groupCount p T:ℝ)/(r:ℝ)-
        groupGap q (1/(t:ℝ)) r p T)-
      max 0 (A-q*((r:ℝ)+1-t)/(t:ℝ))|≤
      A*(ε*B+(B-1)/(4*ε))+(groupCount p U:ℝ)/((t:ℝ)*(U.card:ℝ)):=by
  dsimp only
  let μ:ℝ:=(r:ℝ)*(groupCount p U:ℝ)/(U.card:ℝ)+1
  let B:ℝ:=μ*((U.card:ℝ)+1)/(((groupCount p U:ℝ)+1)*((r:ℝ)+1))
  let A:ℝ:=q*((r:ℝ)+1)/((t:ℝ)*μ)
  let D:ℝ:=q*((r:ℝ)+1-t)/(t:ℝ)
  let C:ℝ:=max 0 (A-D)
  let f (T:Finset α):ℝ:=q-(1/(t:ℝ))*(groupCount p T:ℝ)/(r:ℝ)-groupGap q (1/(t:ℝ)) r p T
  let g (T:Finset α):ℝ:=A*|μ/((groupCount p T:ℝ)+1)-1|+(1/(t:ℝ))*((groupCount p T:ℝ)/(r:ℝ))
  have μp:0<μ:=by dsimp [μ];positivity
  have Ap:0≤A:=by dsimp [A];positivity
  have E(T:Finset α):|f T-C|≤g T:=by
    have H:=high_clip_point q (r:ℝ) (t:ℝ) (groupCount p T:ℝ) μ q0
      (by exact_mod_cast rp) (by exact_mod_cast tp) (by positivity) μp
    dsimp [f,C,A,D,g];unfold groupGap
    convert H using 1 <;> ring
  have L:=subsetAvg_mono U r (fun T=>f T-C) g (fun T _=>(abs_le.mp (E T)).2)
  have L2:=subsetAvg_mono U r (fun T=>C-f T) g (fun T _=>by have H : -g T≤f T-C :=(abs_le.mp (E T)).1;linarith)
  rw [subsetAvg_sub,subsetAvg_const U r hr] at L L2
  have G:subsetAvg U r g≤A*(ε*B+(B-1)/(4*ε))+(groupCount p U:ℝ)/((t:ℝ)*(U.card:ℝ)):=by
    dsimp [g]
    rw [subsetAvg_add,subsetAvg_mul,subsetAvg_mul,group_count_mean U p r hr rp]
    have I:=group_inverse_relative_error U p r hr rp ε ep
    change subsetAvg U r (fun T=>|μ/((groupCount p T:ℝ)+1)-1|)≤ε*B+(B-1)/(4*ε) at I
    have H:=mul_le_mul_of_nonneg_left I Ap
    linarith only [H,show (1/(t:ℝ))*((groupCount p U:ℝ)/(U.card:ℝ))=(groupCount p U:ℝ)/((t:ℝ)*(U.card:ℝ)) by ring]
  change |subsetAvg U r f-C|≤_
  apply abs_le.mpr
  constructor <;> linarith only [L,L2,G]

#print axioms positive_part_lipschitz
#print axioms high_clip_point
#print axioms high_clip_avg_error
end
end HeterogeneousSure
end OrderValue
