import MathProofs.CorrelationGapDiffuseSureLargeOptimal
namespace MathProofs.DiffuseTwoSure
open MeasureTheory intervalIntegral Set
open scoped Interval
noncomputable section
set_option maxHeartbeats 0

def rawKernel (r u:ℝ):ℝ:=r^2+(u^2-(max (u-r) 0)^2)/2
def topKernel (r u v:ℝ):ℝ:=
  let s:=min r v
  s*v+(max (s+u-v) 0)^2/2+r^2-s^2
def gapKernel (r u v:ℝ):ℝ:=
  (max (min r v+u-v) 0)^2/2-excessKernel (min r v) u v

theorem top_kernel_eq (r u v:ℝ)(r0:0 ≤ r)(u0:0 ≤ u)(uv:u ≤ v):
    outerMass r u v=topKernel r u v:=by
  unfold topKernel
  dsimp only
  by_cases H:r≤v
  · rw [min_eq_left H,outer_mass_low r u v r0 H uv]
    ring
  · have V:=le_of_not_ge H
    rw [min_eq_right V,outer_mass_high r u v V,raw_above r u u0 (uv.trans V)]
    rw [show v+u-v=u by ring,max_eq_left u0]
    ring

theorem gap_kernel_low (r u v:ℝ)(rv:r≤v):
    gapKernel r u v=(max (r+u-v) 0)^2/2-excessKernel r u v:=by
  unfold gapKernel
  rw [min_eq_left rv]
theorem gap_kernel_high (r u v:ℝ)(u0:0 ≤ u)(uv:u ≤ v)(vr:v ≤ r):
    gapKernel r u v=0:=by
  unfold gapKernel
  rw [min_eq_right vr,excess_above v u v uv,show v+u-v=u by ring,max_eq_left u0]
  rw [show v^2-v*v+u^2/2=u^2/2 by ring,
      max_eq_left (by positivity : 0≤u^2/2)]
  ring

theorem top_hidden_gap (r u v:ℝ)(r0:0 ≤ r)(u0:0 ≤ u)(uv:u ≤ v):
    topKernel r u v-max (r*v) (rawKernel r u)=gapKernel r u v:=by
  by_cases H:r≤v
  · rw [gap_kernel_low r u v H]
    unfold topKernel rawKernel excessKernel
    rw [min_eq_left H]
    by_cases E:r*v≤r^2+(u^2-(max (u-r) 0)^2)/2
    · rw [max_eq_right E,max_eq_left (show 0≤r^2+(u^2-(max (u-r) 0)^2)/2-r*v by linarith)]
      ring
    · rw [max_eq_left (le_of_not_ge E),max_eq_right (show r^2+(u^2-(max (u-r) 0)^2)/2-r*v≤0 by linarith)]
      ring
  · have V:=le_of_not_ge H
    rw [gap_kernel_high r u v u0 uv V,←top_kernel_eq r u v r0 u0 uv,
      outer_mass_high r u v V]
    have E:rawMass r u=rawKernel r u:=raw_explicit r u r0 u0
    rw [E]
    unfold rawKernel
    rw [max_eq_right (show u-r≤0 by linarith)]
    have Q:=mul_nonneg r0 (sub_nonneg.mpr V)
    rw [max_eq_right (by nlinarith only [Q,sq_nonneg u])]
    ring

theorem diffuse_gap_integral (u v:ℝ)(u0:0 ≤ u)(uv:u ≤ v):
    diffuseR u v-diffuseH u v=∫ r in (0:ℝ)..1,gapKernel r u v:=by
  have RR:(∫ r in (0:ℝ)..1,outerMass r u v+outerMass r v u)=
      ∫ r in (0:ℝ)..1,topKernel r u v+rawKernel r v:=by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hr
    change outerMass r u v+outerMass r v u=topKernel r u v+rawKernel r v
    rw [top_kernel_eq r u v hr.1 u0 uv,low_first r u v hr.1 uv,
      raw_explicit r v hr.1 (u0.trans uv),rawKernel]
  have HH:(∫ r in (0:ℝ)..1,max (r*v) (rawMass r u)+max (r*u) (rawMass r v))=
      ∫ r in (0:ℝ)..1,max (r*v) (rawKernel r u)+rawKernel r v:=by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hr
    change max (r*v) (rawMass r u)+max (r*u) (rawMass r v)=
      max (r*v) (rawKernel r u)+rawKernel r v
    rw [hidden_low_first r u v hr.1 uv,raw_explicit r u hr.1 u0,
      raw_explicit r v hr.1 (u0.trans uv)]
    rfl
  have C:(∫ r in (0:ℝ)..1, (topKernel r u v+rawKernel r v)-
      (max (r*v) (rawKernel r u)+rawKernel r v))=∫ r in (0:ℝ)..1,gapKernel r u v:=by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hr
    change topKernel r u v+rawKernel r v-(max (r*v) (rawKernel r u)+rawKernel r v)=gapKernel r u v
    linarith only [top_hidden_gap r u v hr.1 u0 uv]
  rw [intervalIntegral.integral_sub
    ((by unfold topKernel rawKernel;fun_prop : Continuous (fun r:ℝ=>topKernel r u v+rawKernel r v)).intervalIntegrable 0 1)
    ((by unfold rawKernel;fun_prop : Continuous (fun r:ℝ=>max (r*v) (rawKernel r u)+rawKernel r v)).intervalIntegrable 0 1)] at C
  unfold diffuseR diffuseH
  rw [RR,HH]
  linarith only [C]

theorem gap_scale (c r u v:ℝ)(c0:0 ≤ c):
    gapKernel (c*r) (c*u) (c*v)=c^2*gapKernel r u v:=by
  unfold gapKernel excessKernel
  rw [←mul_min_of_nonneg _ _ c0]
  have M(x:ℝ):max (c*x) 0=c*max x 0:=by
    rw [mul_max_of_nonneg _ _ c0,mul_zero]
  rw [show c*min r v+c*u-c*v=c*(min r v+u-v) by ring,M,
      show c*u-c*min r v=c*(u-min r v) by ring,M]
  have Z:(c*min r v)^2+((c*u)^2-(c*max (u-min r v) 0)^2)/2-(c*min r v)*(c*v)=
      c^2*((min r v)^2+(u^2-(max (u-min r v) 0)^2)/2-min r v*v):=by ring
  rw [Z]
  have M2(x:ℝ):max (c^2*x) 0=c^2*max x 0:=by
    rw [mul_max_of_nonneg _ _ (sq_nonneg c),mul_zero]
  rw [M2]
  ring

#print axioms top_kernel_eq
#print axioms gap_kernel_high
#print axioms top_hidden_gap
#print axioms diffuse_gap_integral
#print axioms gap_scale
end
end MathProofs.DiffuseTwoSure
