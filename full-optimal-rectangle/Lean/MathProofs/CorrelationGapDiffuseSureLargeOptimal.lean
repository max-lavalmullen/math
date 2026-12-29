import MathProofs.CorrelationGapDiffuseSureOuterReduction
namespace MathProofs.DiffuseTwoSure
open MeasureTheory intervalIntegral Set
open scoped Interval
noncomputable section
set_option maxHeartbeats 0

theorem diffuse_loss_nonneg_large (u v:ℝ)(u0:0 ≤ u)(uv:u ≤ v)(v1:1 ≤ v)(d1:v-u ≤ 1):
    0 ≤ diffuseR u v-diffuseH u v:=by
  have E: (∫ r in (0:ℝ)..1,excessKernel r u v) ≤
    ∫ r in (0:ℝ)..1,(max (r-(v-u)) 0)^2/2:=by
    apply intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1)
      ((excess_continuous u v).intervalIntegrable 0 1)
      ((by fun_prop : Continuous (fun r:ℝ=>(max (r-(v-u)) 0)^2/2)).intervalIntegrable 0 1)
    intro r hr
    exact excess_le_square r u v hr.1 u0 uv (hr.2.trans v1)
  rw [positive_square_integral (v-u) (sub_nonneg.mpr uv) d1] at E
  rw [diffuse_revealed_large u v u0 uv v1 d1,hidden_integral_large u v u0 uv v1]
  unfold Rcurved
  linarith only [E]

theorem shift_ratio_large_u (u v:ℝ)(u1:1 ≤ u)(uv:u ≤ v)(d1:v-u ≤ 1):
    (diffuseR u v-diffuseH u v)/diffuseR u v ≤
      (diffuseR 1 (v-u+1)-diffuseH 1 (v-u+1))/diffuseR 1 (v-u+1) ∧
    (1<u → 0<diffuseR 1 (v-u+1)-diffuseH 1 (v-u+1) →
    (diffuseR u v-diffuseH u v)/diffuseR u v <
      (diffuseR 1 (v-u+1)-diffuseH 1 (v-u+1))/diffuseR 1 (v-u+1)):=by
  have uv':(1:ℝ)≤v-u+1:=by linarith
  have d1':v-u+1-1≤1:=by linarith
  have D0:=diffuse_loss_nonneg_large 1 (v-u+1) (by norm_num) uv' uv' d1'
  have RP:0<diffuseR 1 (v-u+1):=by
    rw [diffuse_revealed_large 1 (v-u+1) (by norm_num) uv' uv' d1']
    exact reduced_den_pos 1 _ uv' d1'
  obtain ⟨ER,EH⟩:=shift_large_u u v u1 uv d1
  have Z:diffuseR u v-diffuseH u v=diffuseR 1 (v-u+1)-diffuseH 1 (v-u+1):=by
    rw [ER,EH]
    ring
  rw [Z,ER]
  constructor
  · exact div_le_div_of_nonneg_left D0 RP (by linarith only [u1])
  · intro U DP
    exact div_lt_div_of_pos_left DP RP (by linarith only [U])

theorem diffuse_large_optimal (l u v:ℝ)(lo:lambdaLower<l)(hi:l<lambdaUpper)
    (root:objective l=0)(u0:0 ≤ u)(uv:u ≤ v)(v1:1 ≤ v):
    (diffuseR u v-diffuseH u v)/diffuseR u v ≤ l:=by
  by_cases E:1≤v-u
  · rw [diffuse_gap_zero_large_d u v u0 E,sub_self,zero_div]
    have P:0<lambdaLower:=by norm_num [lambdaLower]
    exact (P.trans lo).le
  · have D:v-u≤1:=le_of_not_ge E
    by_cases U:u≤1
    · exact (diffuse_reduced_sharp_actual l u v lo hi root u0 U v1 D).1
    · have U':1≤u:=le_of_not_ge U
      have V':1≤v-u+1:=by linarith
      have D':v-u+1-1≤1:=by linarith
      exact (shift_ratio_large_u u v U' uv D).1.trans
        (diffuse_reduced_sharp_actual l 1 (v-u+1) lo hi root
          (by norm_num) le_rfl V' D').1

#print axioms diffuse_loss_nonneg_large
#print axioms shift_ratio_large_u
#print axioms diffuse_large_optimal
end
end MathProofs.DiffuseTwoSure
