import MathProofs.OrderValueActiveSecondOrder.ThirdOrderRefinedAlgebra
import MathProofs.OrderValueActiveSecondOrder.ThirdOrderHarmonic
import MathProofs.OrderValueActiveSecondOrder.IntegerParameters
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

def refinedT (b w:ℝ):ℕ:=secondZ b (w^2)
def refinedA (α w:ℝ):ℕ:=secondZ α (w^3)
def refinedV (b w:ℝ):ℝ:=(refinedT b w:ℝ)/w^2
def refinedJ (α w:ℝ):ℝ:=w^3/((refinedA α w:ℝ)+1)
def refinedJ2 (α w:ℝ):ℝ:=w^3/((refinedA α w:ℝ)+2)
def refinedQ (α w:ℝ):ℝ:=(refinedA α w:ℝ)/w^3

def refinedCorrectionBound (b α w:ℝ):ℝ:=
  let u:=w⁻¹
  let v:=refinedV b w
  let j:=refinedJ α w
  let j2:=refinedJ2 α w
  let A:=refinedQ α w
  let D:ℝ:=(1+u^4)*(1+2*u^4)
  (2/5)*(3*u+3*u^5+(3*u^3+2*u^7)/(5*v)+u^3/(2*v)+
    (1+u^4)*j+D*j*j2*(Real.log (2*w^4)/w)/(2*v)+A/v)

theorem refined_parameter_limits (b α:ℝ)(bp:0<b)(ap:0<α):
    Tendsto (refinedV b) atTop (𝓝 b) ∧ Tendsto (refinedJ α) atTop (𝓝 (1/α)) ∧
    Tendsto (refinedJ2 α) atTop (𝓝 (1/α)) ∧ Tendsto (refinedQ α) atTop (𝓝 α):=by
  have P2:Tendsto (fun w:ℝ=>w^2) atTop atTop:=tendsto_pow_atTop (by norm_num)
  have P3:Tendsto (fun w:ℝ=>w^3) atTop atTop:=tendsto_pow_atTop (by norm_num)
  have V:Tendsto (refinedV b) atTop (𝓝 b):=(secondZ_ratio_limit b bp).comp P2
  have Q:Tendsto (refinedQ α) atTop (𝓝 α):=(secondZ_ratio_limit α ap).comp P3
  have I:Tendsto (fun w:ℝ=>1/w^3) atTop (𝓝 0):=by simpa only [one_div] using tendsto_inv_atTop_zero.comp P3
  have J (k:ℝ):Tendsto (fun w:ℝ=>w^3/((refinedA α w:ℝ)+k)) atTop (𝓝 (1/α)):=by
    have H:Tendsto (fun w:ℝ=>refinedQ α w+k*(1/w^3)) atTop (𝓝 α):=by
      simpa using Q.add ((tendsto_const_nhds (x:=k)).mul I)
    have E:=tendsto_const_nhds (x:=(1:ℝ)) |>.div H ap.ne'
    apply E.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with w wp
    unfold refinedQ
    change 1/((refinedA α w:ℝ)/w^3+k*(1/w^3))=w^3/((refinedA α w:ℝ)+k)
    have J:((refinedA α w:ℝ)+k)/w^3=(refinedA α w:ℝ)/w^3+k*(1/w^3):=by ring
    rw [←J,one_div_div]
  exact ⟨V,J 1,J 2,Q⟩

theorem refined_correction_limit (b α:ℝ)(bp:0<b)(ap:0<α):
    Tendsto (refinedCorrectionBound b α) atTop (𝓝 ((2/5)*(1/α+α/b))) :=by
  obtain ⟨V,J,J2,Q⟩:=refined_parameter_limits b α bp ap
  have I:Tendsto (fun w:ℝ=>w⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have I3:Tendsto (fun w:ℝ=>w⁻¹^3) atTop (𝓝 0):=by simpa using I.pow 3
  have I4:Tendsto (fun w:ℝ=>w⁻¹^4) atTop (𝓝 0):=by simpa using I.pow 4
  have I5:Tendsto (fun w:ℝ=>w⁻¹^5) atTop (𝓝 0):=by simpa using I.pow 5
  have I7:Tendsto (fun w:ℝ=>w⁻¹^7) atTop (𝓝 0):=by simpa using I.pow 7
  have D:Tendsto (fun w:ℝ=>(1+w⁻¹^4)*(1+2*w⁻¹^4)) atTop (𝓝 (1:ℝ)):=by
    convert ((tendsto_const_nhds (x:=(1:ℝ))).add I4).mul ((tendsto_const_nhds (x:=(1:ℝ))).add ((tendsto_const_nhds (x:=(2:ℝ))).mul I4)) using 1 <;> norm_num
  have p1:Tendsto (fun w:ℝ=>3*w⁻¹+3*w⁻¹^5) atTop (𝓝 0):=by
    simpa using ((tendsto_const_nhds (x:=(3:ℝ))).mul I).add ((tendsto_const_nhds (x:=(3:ℝ))).mul I5)
  have p2:Tendsto (fun w:ℝ=>(3*w⁻¹^3+2*w⁻¹^7)/(5*refinedV b w)) atTop (𝓝 0):=by
    convert (((tendsto_const_nhds (x:=(3:ℝ))).mul I3).add ((tendsto_const_nhds (x:=(2:ℝ))).mul I7)).div ((tendsto_const_nhds (x:=(5:ℝ))).mul V) (by positivity) using 1 <;> norm_num
  have p3:Tendsto (fun w:ℝ=>w⁻¹^3/(2*refinedV b w)) atTop (𝓝 0):=by
    simpa using I3.div ((tendsto_const_nhds (x:=(2:ℝ))).mul V) (by positivity)
  have p4:Tendsto (fun w:ℝ=>(1+w⁻¹^4)*refinedJ α w) atTop (𝓝 (1/α)):=by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).add I4).mul J
  have p5:Tendsto (fun w:ℝ=>(1+w⁻¹^4)*(1+2*w⁻¹^4)*refinedJ α w*refinedJ2 α w*(Real.log (2*w^4)/w)/(2*refinedV b w)) atTop (𝓝 0):=by
    simpa using ((((D.mul J).mul J2).mul panel_log_ratio_limit).div ((tendsto_const_nhds (x:=(2:ℝ))).mul V) (by positivity))
  have p6:Tendsto (fun w:ℝ=>refinedQ α w/refinedV b w) atTop (𝓝 (α/b)):=Q.div V bp.ne'
  unfold refinedCorrectionBound
  convert (tendsto_const_nhds (x:=(2/5:ℝ))).mul (((((p1.add p2).add p3).add p4).add p5).add p6) using 1 <;> simp

#print axioms refined_parameter_limits
#print axioms refined_correction_limit
end
end HeterogeneousSure
end OrderValue
