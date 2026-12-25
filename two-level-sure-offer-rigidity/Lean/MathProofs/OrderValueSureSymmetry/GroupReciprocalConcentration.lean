import MathProofs.OrderValueSureSymmetry.GroupExactReciprocal
import MathProofs.OrderValueSureSymmetry.GroupGapAverage
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1500000
variable {α:Type*}[DecidableEq α]

/-- A Jensen deficit for reciprocal means bounds absolute relative
reciprocal error. No variance formula or independence is needed. -/
theorem reciprocal_abs_point (y ε:ℝ)(yp:0<y)(ep:0<ε):
    |1/y-1|≤ε/y+(y+1/y-2)/(4*ε):=by
  have E:|1/y-1|=|1-y|/y:=by
    rw [show 1/y-1=(1-y)/y by field_simp]
    rw [abs_div,abs_of_pos yp]
  rw [E]
  have F:ε/y+(y+1/y-2)/(4*ε)=(ε+(1-y)^2/(4*ε))/y:=by field_simp [yp.ne',ep.ne'];ring
  rw [F]
  apply div_le_div_of_nonneg_right _ yp.le
  apply sub_nonneg.mp
  rw [show ε+(1-y)^2/(4*ε)-|1-y|=(|1-y|-2*ε)^2/(4*ε) by
    have H:=sq_abs (1-y)
    field_simp [ep.ne']
    nlinarith only [H]]
  positivity

theorem group_count_mean_add_one (U:Finset α)(p:α→Prop)[DecidablePred p](r:ℕ)(hr:r≤U.card)(rp:0<r):
    subsetAvg U r (fun T=>(groupCount p T:ℝ)+1)=
      (r:ℝ)*(groupCount p U:ℝ)/(U.card:ℝ)+1:=by
  rw [subsetAvg_add,subsetAvg_const U r hr 1]
  have H:=group_count_mean U p r hr rp
  have E:subsetAvg U r (fun T=>(groupCount p T:ℝ))=(r:ℝ)*subsetAvg U r (fun T=>(groupCount p T:ℝ)/(r:ℝ)):=by
    rw [←subsetAvg_mul];apply subsetAvg_congr;intro T h
    field_simp
  rw [E,H];ring

theorem group_inverse_relative_error (U:Finset α)(p:α→Prop)[DecidablePred p](r:ℕ)(hr:r≤U.card)(rp:0<r)
    (ε:ℝ)(ep:0<ε):
    let μ:ℝ:=(r:ℝ)*(groupCount p U:ℝ)/(U.card:ℝ)+1
    let B:ℝ:=μ*((U.card:ℝ)+1)/(((groupCount p U:ℝ)+1)*((r:ℝ)+1))
    subsetAvg U r (fun T=>|μ/((groupCount p T:ℝ)+1)-1|)≤ε*B+(B-1)/(4*ε):=by
  dsimp only
  let μ:ℝ:=(r:ℝ)*(groupCount p U:ℝ)/(U.card:ℝ)+1
  let B:ℝ:=μ*((U.card:ℝ)+1)/(((groupCount p U:ℝ)+1)*((r:ℝ)+1))
  have mp:0<μ:=by dsimp [μ];positivity
  let y (T:Finset α):ℝ:=((groupCount p T:ℝ)+1)/μ
  have Y:subsetAvg U r y=1:=by
    calc
      _=(1/μ)*subsetAvg U r (fun T=>(groupCount p T:ℝ)+1):=by rw [←subsetAvg_mul];apply subsetAvg_congr;intro T h;dsimp [y];ring
      _=1:=by rw [group_count_mean_add_one U p r hr rp];change (1/μ)*μ=1;field_simp
  have I:subsetAvg U r (fun T=>1/y T)≤B:=by
    calc
      _=μ*subsetAvg U r (fun T=>1/((groupCount p T:ℝ)+1)):=by
        rw [←subsetAvg_mul];apply subsetAvg_congr;intro T h;dsimp [y];field_simp
      _≤μ*(((U.card:ℝ)+1)/(((groupCount p U:ℝ)+1)*((r:ℝ)+1))):=mul_le_mul_of_nonneg_left (inverse_count_average_le U p r hr) mp.le
      _=B:=by dsimp [B];ring
  have L:=subsetAvg_mono U r (fun T=>|1/y T-1|) (fun T=>ε*(1/y T)+(1/(4*ε))*(y T+1/y T-2)) (fun T h=>by
    have Q:=reciprocal_abs_point (y T) ε (by dsimp [y];positivity) ep
    convert Q using 1 <;> ring)
  rw [subsetAvg_add,subsetAvg_mul,subsetAvg_mul,subsetAvg_sub,subsetAvg_add,subsetAvg_const U r hr,Y] at L
  have E:subsetAvg U r (fun T=>|1/y T-1|)=subsetAvg U r (fun T=>|μ/((groupCount p T:ℝ)+1)-1|):=by
    apply subsetAvg_congr;intro T h;dsimp [y];rw [one_div_div]
  rw [E] at L
  have IC:=mul_le_mul_of_nonneg_left I ep.le
  have IC2:=mul_le_mul_of_nonneg_left I (show 0≤1/(4*ε) by positivity)
  change _≤ε*B+(B-1)/(4*ε)
  linarith only [L,IC,IC2,show (1/(4*ε))*(B-1)=(B-1)/(4*ε) by ring]

#print axioms reciprocal_abs_point
#print axioms group_count_mean_add_one
#print axioms group_inverse_relative_error
end
end HeterogeneousSure
