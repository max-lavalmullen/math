import MathProofs.CorrelationGapDiffuseSureMeshTransport
namespace MathProofs.DiffuseTwoSure
open Finset MeasureTheory intervalIntegral Set MathProofs.TwoSureAffineEnvelope
open scoped Interval
noncomputable section
set_option maxHeartbeats 0
variable {ι:Type*} [DecidableEq ι]

theorem total_le_hidden (S:Finset ι)(a:ι→ℝ)(u v:ℝ):
    total a S  ≤  subsetHidden S a u v:=by
  have B(T:Finset ι)(q r:ℝ):total a T  ≤  hiddenOuter T a q r:=by
    have M:=avg_mono (wMask T) (fun _=>total a T) (stage (total a T) r (zMask T a))
      (mask_nonneg T) (fun i=>by unfold stage pos;linarith [le_max_right (r-zMask T a i) (0:ℝ)])
    rw [avg_const _ (mask_total T)] at M
    exact M.trans (le_max_right _ _)
  have E:∑T∈S.powerset,outerWeight S T*(2*total a T) ≤ 
      ∑T∈S.powerset,outerWeight S T*(hiddenOuter T a u v+hiddenOuter T a v u):=by
    apply sum_le_sum
    intro T _
    apply mul_le_mul_of_nonneg_left _ (outerWeight_nonneg S T)
    linarith only [B T u v,B T v u]
  have Q:(∑T∈S.powerset,outerWeight S T*(2*total a T))=2*(total a S/3):=by
    rw [←outerWeight_mean S a,mul_sum]
    apply sum_congr rfl
    intro T _
    ring
  rw [Q] at E
  unfold subsetHidden
  linarith only [E]

theorem radial_revealed_lower (p q v:ℝ):p ≤ contRevealed p q v:=by
  have E:(∫ x in (0:ℝ)..1,(p:ℝ)) ≤ 
     ∫ x in (0:ℝ)..1,max q (stageAt p v (x*p)):=by
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_const : Continuous (fun _ :ℝ=>p)).intervalIntegrable 0 1)
      ((by unfold stageAt;fun_prop : Continuous (fun x:ℝ=>max q (stageAt p v (x*p)))).intervalIntegrable 0 1)
    intro x hx
    unfold stageAt
    have A:=le_max_right q (p+max (v-x*p) 0)
    linarith only [A,le_max_right (v-x*p) (0:ℝ)]
  rw [intervalIntegral.integral_const] at E
  simpa only [sub_zero,one_smul,contRevealed] using E

theorem diffuseR_ge_one (u v:ℝ):1 ≤ diffuseR u v:=by
  have B(q r:ℝ):(∫ p in (0:ℝ)..1,p^2) ≤ 
      ∫ p in (0:ℝ)..1,p*contRevealed p q r:=by
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((by fun_prop : Continuous (fun p:ℝ=>p^2)).intervalIntegrable 0 1)
      ((continuous_id.mul (contRevealed_cont q r)).intervalIntegrable 0 1)
    intro p hp
    have E:=mul_le_mul_of_nonneg_left (radial_revealed_lower p q r) hp.1
    change p^2 ≤ p*contRevealed p q r
    nlinarith only [E]
  have X:=B u v
  have Y:=B v u
  rw [integral_pow] at X Y
  norm_num at X Y
  rw [diffuseR_split]
  linarith only [X,Y]

theorem ratio_distance_bound (h r H R E:ℝ)(r1:1 ≤ r)(R1:1 ≤ R)
    (h0:0 ≤ h)(hr:h ≤ r)(E0:0 ≤ E)(A:|h-H| ≤ E)(B:|r-R| ≤ E):
    |h/r-H/R| ≤ 2*E:=by
  have rp:0<r:=by linarith
  have Rp:0<R:=by linarith
  have q0:0 ≤ h/r:=div_nonneg h0 rp.le
  have q1:h/r ≤ 1:=(div_le_iff₀ rp).2 (by simpa using hr)
  have Z:h/r-H/R=((h-H)+(h/r)*(R-r))/R:=by
    field_simp [ne_of_gt rp,ne_of_gt Rp] <;> ring
  rw [Z,abs_div,abs_of_nonneg Rp.le]
  apply (div_le_iff₀ Rp).2
  have L:=abs_add_le (h-H) ((h/r)*(R-r))
  rw [abs_mul,abs_of_nonneg q0,abs_sub_comm R r] at L
  have M:=mul_le_mul_of_nonneg_right q1 (abs_nonneg (r-R))
  have N:=mul_le_mul_of_nonneg_left R1 (show 0 ≤ 2*E by positivity)
  linarith only [L,M,N,A,B]

theorem actual_ratio_mesh (S:Finset ι)(a:ι→ℝ)(e u v:ℝ)(e0:0 ≤ e)
    (A:∀i∈S,0 ≤ a i ∧ a i ≤ e)(N:total a S=1):
    |subsetHidden S a u v/subsetRevealed S a u v-diffuseH u v/diffuseR u v| ≤ 2*Real.sqrt e:=by
  have H0:=total_le_hidden S a u v
  rw [N] at H0
  have HR:=subsetRevealed_ge_hidden S a u v
  exact ratio_distance_bound _ _ _ _ _ (H0.trans HR) (diffuseR_ge_one _ _)
    (by linarith only [H0]) HR (Real.sqrt_nonneg _) (actual_hidden_mesh S a e u v e0 A N)
    (actual_revealed_mesh S a e u v e0 A N)

theorem diffuse_retention_identity (u v:ℝ):
    diffuseH u v/diffuseR u v=1-(diffuseR u v-diffuseH u v)/diffuseR u v:=by
  have R:=diffuseR_ge_one u v
  field_simp [show diffuseR u v ≠ 0 by linarith]

theorem mesh_panel_lower (l:ℝ)(lo:lambdaLower<l)(hi:l<lambdaUpper)(root:objective l=0)
    (S:Finset ι)(a:ι→ℝ)(e:ℝ)(e0:0 ≤ e)(A:∀i∈S,0 ≤ a i ∧ a i ≤ e)(N:total a S=1)
    (u v:ℝ)(u0:0 ≤ u)(uv:u ≤ v):
    1-l-2*Real.sqrt e ≤ subsetHidden S a u v/subsetRevealed S a u v:=by
  have M:=abs_le.mp (actual_ratio_mesh S a e u v e0 A N)
  have B:=(diffuse_global_sharp l u v lo hi root u0 uv).1
  rw [diffuse_retention_identity] at M
  linarith only [M.1,B]

theorem mesh_panel_witness (l:ℝ)(lo:lambdaLower<l)(hi:l<lambdaUpper)(root:objective l=0)
    (S:Finset ι)(a:ι→ℝ)(e:ℝ)(e0:0 ≤ e)(A:∀i∈S,0 ≤ a i ∧ a i ≤ e)(N:total a S=1):
    ∃u v:ℝ,0 ≤ u ∧ u ≤ v ∧ subsetHidden S a u v/subsetRevealed S a u v ≤ 1-l+2*Real.sqrt e:=by
  obtain ⟨u,v,U,V,Q⟩:=diffuse_sharp_attained l lo hi root
  have M:=abs_le.mp (actual_ratio_mesh S a e u v e0 A N)
  rw [diffuse_retention_identity,Q] at M
  exact ⟨u,v,U,V,by linarith only [M.2]⟩

#print axioms total_le_hidden
#print axioms diffuseR_ge_one
#print axioms ratio_distance_bound
#print axioms actual_ratio_mesh
#print axioms mesh_panel_lower
#print axioms mesh_panel_witness
end
end MathProofs.DiffuseTwoSure
