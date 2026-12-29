import MathProofs.CorrelationGapDiffuseSureActualIntegrals
import MathProofs.CorrelationGapDiffuseSureReduced
namespace MathProofs.DiffuseTwoSure
open MeasureTheory intervalIntegral Set
open scoped Interval
noncomputable section
set_option maxHeartbeats 0

theorem excess_zero_low (u v r : ℝ) (r0 : 0≤r) (ru : r≤u) (A : u/2≤v-u) :
    excessKernel r u v=0 := by
  rw [excess_below r u v ru]
  have P:=mul_nonpos_of_nonneg_of_nonpos r0 (show r/2-(v-u)≤0 by linarith)
  exact max_eq_right (by nlinarith only [P])

theorem diffuse_high_excess (u v : ℝ) (u0 : 0≤u) (u1 : u≤1)
    (A : u/2≤v-u) (B : 1+u^2/2≤v) :
    (∫ r in (0:ℝ)..1, excessKernel r u v)=0 := by
  calc
    _ = ∫ _ in (0:ℝ)..1, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hr
      by_cases H:r≤u
      · exact excess_zero_low u v r hr.1 H A
      · have ur:=le_of_not_ge H
        change excessKernel r u v=0
        rw [excess_above r u v ur]
        have P:=mul_nonneg hr.1 (sub_nonneg.mpr B)
        have Q:=mul_nonneg u0 (sub_nonneg.mpr u1)
        have T:=mul_nonneg (sub_nonneg.mpr hr.2) (show 0≤r-u^2/2 by nlinarith only [Q,ur,u0])
        exact max_eq_right (by nlinarith only [P,T])
    _ = 0 := by simp

theorem diffuse_curved_excess (u v : ℝ) (u0 : 0≤u) (u1 : u≤1) (v1 : 1≤v)
    (A : u/2≤v-u) (B : v≤1+u^2/2) :
    (∫ r in (0:ℝ)..1, excessKernel r u v)=
      (1-(threshold u v)^3)/3-v*(1-(threshold u v)^2)/2+
        u^2*(1-threshold u v)/2 := by
  obtain ⟨tp,ut,t1,te⟩:=threshold_props u v u0 u1 v1 A B
  let t:=threshold u v
  have TO: v≤t+u := by
    have X:=mul_nonneg u0 (sub_nonneg.mpr ut)
    by_contra H
    have P:=mul_pos tp (show 0<v-t-u by linarith)
    change t^2-v*t+u^2/2=0 at te
    nlinarith only [P,X,te,sq_nonneg u]
  have C:=excess_continuous u v
  have L:(∫ r in (0:ℝ)..t,excessKernel r u v)=0:=by
    calc
      _ = ∫ _ in (0:ℝ)..t,(0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le tp.le] at hr
        by_cases H:r≤u
        · exact excess_zero_low u v r hr.1 H A
        · have ur:=le_of_not_ge H
          change excessKernel r u v=0
          rw [excess_above r u v ur]
          have P:=mul_nonpos_of_nonpos_of_nonneg (show r-t≤0 by linarith [hr.2])
            (show 0≤r+t-v by linarith)
          change t^2-v*t+u^2/2=0 at te
          exact max_eq_right (by nlinarith only [P,te])
      _=0:=by simp
  have R:(∫ r in t..1,excessKernel r u v)=
      (1-t^3)/3-v*(1-t^2)/2+u^2*(1-t)/2:=by
    calc
      _ = ∫ r in t..1,(1:ℝ)*r^2+(-v)*r+u^2/2 := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le t1] at hr
        change excessKernel r u v=(1:ℝ)*r^2+(-v)*r+u^2/2
        rw [excess_above r u v (ut.trans hr.1)]
        have P:=mul_nonneg (sub_nonneg.mpr hr.1) (show 0≤r+t-v by linarith [hr.1])
        change t^2-v*t+u^2/2=0 at te
        rw [max_eq_left (by nlinarith only [P,te])]
        ring
      _ = _ := by rw [quadratic_integral]; ring
  change (∫ r in (0:ℝ)..1,excessKernel r u v)=_
  rw [←intervalIntegral.integral_add_adjacent_intervals (C.intervalIntegrable 0 t) (C.intervalIntegrable t 1),L,R,zero_add]

theorem diffuse_reduced_loss_actual (u v : ℝ) (u0 : 0≤u) (u1 : u≤1)
    (v1 : 1≤v) (d1 : v-u≤1) :
    diffuseR u v-diffuseH u v=reducedLoss u v := by
  unfold reducedLoss
  by_cases A:v-u≤u/2
  · rw [if_pos A,diffuse_loss_main u v u0 u1 v1 A]
  · rw [if_neg A,diffuse_revealed_reduced u v u0 u1 v1 d1,
      hidden_integral_reduced u v u0 u1 v1]
    by_cases B:1+u^2/2≤v
    · rw [if_pos B,diffuse_high_excess u v u0 u1 (le_of_not_ge A) B]
      unfold Rcurved tailLoss
      ring
    · rw [if_neg B,diffuse_curved_excess u v u0 u1 v1 (le_of_not_ge A) (le_of_not_ge B)]
      unfold Rcurved Dcurved
      ring

theorem diffuse_reduced_sharp_actual (l u v : ℝ) (lo:lambdaLower<l) (hi:l<lambdaUpper)
    (root:objective l=0) (u0 : 0≤u) (u1 : u≤1) (v1 : 1≤v) (d1 : v-u≤1) :
    (diffuseR u v-diffuseH u v)/diffuseR u v≤l ∧
      ((diffuseR u v-diffuseH u v)/diffuseR u v=l ↔ u=1-Xcrit l ∧ v=u+Bcrit l) := by
  rw [diffuse_reduced_loss_actual u v u0 u1 v1 d1,
    diffuse_revealed_reduced u v u0 u1 v1 d1]
  exact reduced_sharp l u v lo hi root u0 u1 v1 d1

#print axioms diffuse_high_excess
#print axioms diffuse_curved_excess
#print axioms diffuse_reduced_loss_actual
#print axioms diffuse_reduced_sharp_actual
end
end MathProofs.DiffuseTwoSure
