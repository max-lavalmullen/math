import MathProofs.CorrelationGapDiffuseSureSmallScale
namespace MathProofs.DiffuseTwoSure
open MeasureTheory intervalIntegral Set
open scoped Interval
noncomputable section
set_option maxHeartbeats 0
theorem positive_square_integral_to (d b : ℝ) (d0 : 0 ≤ d) (d1 : d ≤ b) :
    (∫ r in (0:ℝ)..b, (max (r-d) 0)^2/2) = (b-d)^3/6 := by
  have C : Continuous (fun r : ℝ => (max (r-d) 0)^2/2) := by fun_prop
  have L : (∫ r in (0:ℝ)..d, (max (r-d) 0)^2/2) = 0 := by
    calc
      _ = ∫ _ in (0:ℝ)..d, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro r hr
        dsimp only
        rw [uIcc_of_le d0] at hr
        rw [max_eq_right (by linarith [hr.2])]
        norm_num
      _ = 0 := by simp
  have R : (∫ r in d..b, (max (r-d) 0)^2/2) = (b-d)^3/6 := by
    calc
      _ = ∫ r in d..b, (1/2:ℝ)*r^2-d*r+d^2/2 := by
        apply intervalIntegral.integral_congr
        intro r hr
        dsimp only
        rw [uIcc_of_le d1] at hr
        rw [max_eq_left (by linarith [hr.1])]
        ring
      _ = _ := by
        simp only [sub_eq_add_neg, ← neg_mul]
        rw [quadratic_integral]
        ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (C.intervalIntegrable 0 d) (C.intervalIntegrable d b), L, R, zero_add]


theorem small_revealed_formula (u v:ℝ)(u0:0 ≤ u)(uv:u ≤ v)(v1:v ≤ 1):
    diffuseR u v=1+v^2/2+u^3/6+u^2*(1-v)/2:=by
  have v0:=u0.trans uv
  let f:=fun r:ℝ=>topKernel r u v+rawKernel r v
  have C:Continuous f:=by dsimp [f,topKernel,rawKernel];fun_prop
  have E:(∫ r in (0:ℝ)..1,outerMass r u v+outerMass r v u)=∫ r in (0:ℝ)..1,f r:=by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hr
    change outerMass r u v+outerMass r v u=topKernel r u v+rawKernel r v
    rw [top_kernel_eq r u v hr.1 u0 uv,low_first r u v hr.1 uv,
      raw_explicit r v hr.1 v0,rawKernel]
  have A:(∫ r in (0:ℝ)..v,f r)=
    ∫ r in (0:ℝ)..v,(1/2:ℝ)*r^2+(2*v)*r+0+(max (r-(v-u)) 0)^2/2:=by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le v0] at hr
    change topKernel r u v+rawKernel r v=_
    unfold topKernel rawKernel
    dsimp only
    rw [min_eq_left hr.2,max_eq_left (show 0≤v-r by linarith only [hr.2]),
      show r+u-v=r-(v-u) by ring]
    ring
  have B:(∫ r in v..1,f r)=∫ r in v..1,(2:ℝ)*r^2+0*r+(u^2+v^2)/2:=by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le v1] at hr
    change topKernel r u v+rawKernel r v=_
    rw [←top_kernel_eq r u v (v0.trans hr.1) u0 uv,outer_mass_high r u v hr.1,
      raw_above r u u0 (uv.trans hr.1)]
    unfold rawKernel
    rw [max_eq_right (show v-r≤0 by linarith only [hr.1])]
    ring
  unfold diffuseR
  rw [E,←intervalIntegral.integral_add_adjacent_intervals (C.intervalIntegrable 0 v) (C.intervalIntegrable v 1),A,B,
    intervalIntegral.integral_add
      ((by fun_prop:Continuous (fun r:ℝ=>(1/2:ℝ)*r^2+(2*v)*r+0)).intervalIntegrable 0 v)
      ((by fun_prop:Continuous (fun r:ℝ=>(max (r-(v-u)) 0)^2/2)).intervalIntegrable 0 v),
    quadratic_integral,quadratic_integral,positive_square_integral_to (v-u) v (sub_nonneg.mpr uv) (by linarith)]
  ring

theorem small_gap_scaling (u v:ℝ)(u0:0 ≤ u)(uv:u ≤ v)(v0:0 < v)(v1:v ≤ 1):
    diffuseR u v-diffuseH u v=v^3*(diffuseR (u/v) 1-diffuseH (u/v) 1):=by
  have w0:0 ≤ u/v:=div_nonneg u0 v0.le
  have w1:u/v≤1:=(div_le_iff₀ v0).2 (by simpa using uv)
  rw [diffuse_gap_integral u v u0 uv,diffuse_gap_integral (u/v) 1 w0 w1]
  have C:Continuous (fun r:ℝ=>gapKernel r u v):=by unfold gapKernel excessKernel;fun_prop
  have Z:(∫ r in v..1,gapKernel r u v)=0:=by
    calc
      _ = ∫ _ in v..1,(0:ℝ):=by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le v1] at hr
        exact gap_kernel_high r u v u0 uv hr.1
      _=0:=by simp
  have E:(∫ r in (0:ℝ)..1,gapKernel (v*r) u v)=
    v^2*∫ r in (0:ℝ)..1,gapKernel r (u/v) 1:=by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    change gapKernel (v*r) u v=v^2*gapKernel r (u/v) 1
    have Q:v*(u/v)=u:=by field_simp [ne_of_gt v0]
    calc
      _=gapKernel (v*r) (v*(u/v)) (v*1):=by rw [Q,mul_one]
      _=_:=gap_scale v r (u/v) 1 v0.le
  have T:=intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1)
      (fun r:ℝ=>gapKernel r u v) v
  simp only [mul_zero,mul_one,smul_eq_mul] at T
  rw [E] at T
  rw [←intervalIntegral.integral_add_adjacent_intervals (C.intervalIntegrable 0 v) (C.intervalIntegrable v 1),Z,add_zero,←T]
  ring

theorem small_revealed_dominates (u v:ℝ)(u0:0 ≤ u)(uv:u ≤ v)(v0:0 < v)(v1:v ≤ 1):
    v^3*diffuseR (u/v) 1 ≤ diffuseR u v:=by
  have w0:0 ≤ u/v:=div_nonneg u0 v0.le
  have w1:u/v≤1:=(div_le_iff₀ v0).2 (by simpa using uv)
  rw [small_revealed_formula (u/v) 1 w0 w1 le_rfl,small_revealed_formula u v u0 uv v1]
  have Q : v^3*(u/v)^3=u^3:=by field_simp [ne_of_gt v0]
  have E:(1-v)*(1+v+(3/2)*v^2)+u^2*(1-v)/2≥0:=add_nonneg (mul_nonneg (sub_nonneg.mpr v1) (by positivity)) (div_nonneg (mul_nonneg (sq_nonneg u) (sub_nonneg.mpr v1)) (by norm_num))
  nlinarith only [Q,E]

#print axioms positive_square_integral_to
#print axioms small_revealed_formula
#print axioms small_gap_scaling
#print axioms small_revealed_dominates
end
end MathProofs.DiffuseTwoSure
