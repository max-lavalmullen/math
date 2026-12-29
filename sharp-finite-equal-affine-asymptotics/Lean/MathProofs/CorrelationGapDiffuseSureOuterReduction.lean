import MathProofs.CorrelationGapDiffuseSureActualCurved
namespace MathProofs.DiffuseTwoSure
open MeasureTheory intervalIntegral Set
open scoped Interval
noncomputable section
set_option maxHeartbeats 0
theorem diffuse_revealed_large (u v : ℝ) (u0 : 0 ≤ u) (uv : u ≤ v)
    (v1 : 1 ≤ v) (d1 : v-u ≤ 1) :
    diffuseR u v = Rcurved u v := by
  have E : (∫ r in (0:ℝ)..1, outerMass r u v + outerMass r v u) =
      (∫ r in (0:ℝ)..1, (1/2:ℝ)*r^2 + (2*v)*r + 0 + (max (r-(v-u)) 0)^2/2) := by
    apply intervalIntegral.integral_congr
    intro r hr
    dsimp only
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hr
    rw [outer_mass_low r u v hr.1 (hr.2.trans v1) uv,
      low_first r u v hr.1 uv, raw_below r v hr.1 (hr.2.trans v1)]
    rw [show r+u-v = r-(v-u) by ring]
    ring
  unfold diffuseR Rcurved
  rw [E, intervalIntegral.integral_add
    ((by fun_prop : Continuous (fun r : ℝ => (1/2:ℝ)*r^2+(2*v)*r+0)).intervalIntegrable 0 1)
    ((by fun_prop : Continuous (fun r : ℝ => (max (r-(v-u)) 0)^2/2)).intervalIntegrable 0 1),
    quadratic_integral, positive_square_integral (v-u) (sub_nonneg.mpr uv) d1]
  ring

theorem hidden_integral_large (u v : ℝ) (u0 : 0 ≤ u) (uv : u ≤ v) (v1 : 1 ≤ v) :
    diffuseH u v = 1/2+v+∫ r in (0:ℝ)..1, excessKernel r u v := by
  have E : (∫ r in (0:ℝ)..1, max (r*v) (rawMass r u) + max (r*u) (rawMass r v)) =
      (∫ r in (0:ℝ)..1, (1/2:ℝ)*r^2+(2*v)*r+0+excessKernel r u v) := by
    apply intervalIntegral.integral_congr
    intro r hr
    dsimp only
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hr
    rw [hidden_low_first r u v hr.1 uv, raw_below r v hr.1 (hr.2.trans v1),
      raw_explicit r u hr.1 u0]
    unfold excessKernel
    by_cases H:r*v≤r^2+(u^2-(max (u-r) 0)^2)/2
    · rw [max_eq_right H, max_eq_left (show 0≤r^2+(u^2-(max (u-r) 0)^2)/2-r*v by linarith)]
      ring
    · rw [max_eq_left (le_of_not_ge H), max_eq_right (show r^2+(u^2-(max (u-r) 0)^2)/2-r*v≤0 by linarith)]
      ring
  unfold diffuseH
  rw [E,intervalIntegral.integral_add
    ((by fun_prop : Continuous (fun r : ℝ => (1/2:ℝ)*r^2+(2*v)*r+0)).intervalIntegrable 0 1)
    ((excess_continuous u v).intervalIntegrable 0 1),quadratic_integral]
  ring


theorem outer_mass_ge (r u v:ℝ)(r0:0 ≤ r):
    max (r*v) (rawMass r u) ≤ outerMass r u v :=by
  apply max_le
  · unfold outerMass
    have H:=intervalIntegral.integral_mono_on r0
      (continuous_const.intervalIntegrable (0:ℝ) r : IntervalIntegrable (fun _ : ℝ=>v) volume 0 r)
      ((by fun_prop : Continuous (fun t:ℝ=>max v (r+max (u-t) 0))).intervalIntegrable 0 r)
      (fun _ _=>le_max_left _ _)
    rw [intervalIntegral.integral_const] at H
    simpa [smul_eq_mul,mul_comm] using H
  · unfold rawMass outerMass
    exact intervalIntegral.integral_mono_on r0
      ((by fun_prop : Continuous (fun t:ℝ=>r+max (u-t) 0)).intervalIntegrable 0 r)
      ((by fun_prop : Continuous (fun t:ℝ=>max v (r+max (u-t) 0))).intervalIntegrable 0 r)
      (fun _ _=>le_max_right _ _)

theorem excess_le_square (r u v:ℝ)(r0:0 ≤ r)(u0:0 ≤ u)(uv:u ≤ v)(rv:r ≤ v):
    excessKernel r u v ≤ (max (r-(v-u)) 0)^2/2:=by
  have X:=outer_mass_ge r u v r0
  rw [outer_mass_low r u v r0 rv uv,raw_explicit r u r0 u0] at X
  unfold excessKernel
  apply max_le
  · have E:=le_max_right (r*v) (r^2+(u^2-(max (u-r) 0)^2)/2)
    rw [show r+u-v=r-(v-u) by ring] at X
    linarith only [E,X]
  · positivity

theorem excess_zero_large_d (r u v:ℝ)(r0:0 ≤ r)(r1:r ≤ 1)(u0:0 ≤ u)(d1:1 ≤ v-u):
    excessKernel r u v=0:=by
  have X:=excess_le_square r u v r0 u0 (by linarith) (by linarith)
  rw [max_eq_right (show r-(v-u)≤0 by linarith)] at X
  norm_num at X
  exact le_antisymm X (le_max_right _ _)

theorem diffuse_gap_zero_large_d (u v:ℝ)(u0:0 ≤ u)(d1:1 ≤ v-u):
    diffuseH u v=diffuseR u v:=by
  have uv:u ≤ v:=by linarith
  have v1:1 ≤ v:=by linarith
  have E:(∫ r in (0:ℝ)..1,outerMass r u v+outerMass r v u)=
    ∫ r in (0:ℝ)..1,(1/2:ℝ)*r^2+(2*v)*r+0:=by
    apply intervalIntegral.integral_congr
    intro r hr
    dsimp only
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hr
    rw [outer_mass_low r u v hr.1 (hr.2.trans v1) uv,low_first r u v hr.1 uv,
        raw_below r v hr.1 (hr.2.trans v1),max_eq_right (show r+u-v≤0 by linarith [hr.2])]
    ring
  have Z:(∫ r in (0:ℝ)..1,excessKernel r u v)=0:=by
    calc
      _ = ∫ _ in (0:ℝ)..1,(0:ℝ):=by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hr
        exact excess_zero_large_d r u v hr.1 hr.2 u0 d1
      _=0:=by simp
  rw [hidden_integral_large u v u0 uv v1,Z,diffuseR,E,quadratic_integral]
  ring

theorem shifted_excess (u v:ℝ)(u1:1 ≤ u)(uv:u ≤ v):
    (∫ r in (0:ℝ)..1,excessKernel r u v)=
      ∫ r in (0:ℝ)..1,excessKernel r 1 (v-u+1):=by
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hr
  change excessKernel r u v=excessKernel r 1 (v-u+1)
  rw [excess_below r u v (hr.2.trans u1),excess_below r 1 (v-u+1) hr.2]
  congr 1 <;> ring

theorem shift_large_u (u v:ℝ)(u1:1 ≤ u)(uv:u ≤ v)(d1:v-u ≤ 1):
    diffuseR u v=diffuseR 1 (v-u+1)+(u-1) ∧
    diffuseH u v=diffuseH 1 (v-u+1)+(u-1):=by
  have u0:0 ≤ u:=by linarith
  have v1:1 ≤ v:=u1.trans uv
  have uv':(1:ℝ) ≤ v-u+1:=by linarith
  have d1':v-u+1-1≤1:=by linarith
  constructor
  · rw [diffuse_revealed_large u v u0 uv v1 d1,
      diffuse_revealed_large 1 (v-u+1) (by norm_num) uv' uv' d1']
    unfold Rcurved
    ring
  · rw [hidden_integral_large u v u0 uv v1,
      hidden_integral_large 1 (v-u+1) (by norm_num) uv' uv',shifted_excess u v u1 uv]
    ring

#print axioms diffuse_revealed_large
#print axioms hidden_integral_large
#print axioms outer_mass_ge
#print axioms excess_le_square
#print axioms diffuse_gap_zero_large_d
#print axioms shift_large_u
end
end MathProofs.DiffuseTwoSure
