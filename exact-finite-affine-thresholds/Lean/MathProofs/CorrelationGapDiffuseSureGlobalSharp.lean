import MathProofs.CorrelationGapDiffuseSureSmallOptimal
namespace MathProofs.DiffuseTwoSure
open MeasureTheory intervalIntegral Set
open scoped Interval
noncomputable section
set_option maxHeartbeats 0

theorem small_revealed_strict (u v:ℝ)(u0:0 ≤ u)(uv:u ≤ v)(v0:0 < v)(v1:v < 1):
    v^3*diffuseR (u/v) 1 < diffuseR u v:=by
  have w0:0 ≤ u/v:=div_nonneg u0 v0.le
  have w1:u/v≤1:=(div_le_iff₀ v0).2 (by simpa using uv)
  rw [small_revealed_formula (u/v) 1 w0 w1 le_rfl,small_revealed_formula u v u0 uv v1.le]
  have Q:v^3*(u/v)^3=u^3:=by field_simp [ne_of_gt v0]
  have E:0<(1-v)*(1+v+(3/2)*v^2)+u^2*(1-v)/2:=
    add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr v1) (by positivity))
      (div_nonneg (mul_nonneg (sq_nonneg u) (sub_nonneg.mpr v1.le)) (by norm_num))
  nlinarith only [Q,E]

theorem small_ratio_compare (u v:ℝ)(u0:0 ≤ u)(uv:u ≤ v)(v0:0 < v)(v1:v ≤ 1):
    (diffuseR u v-diffuseH u v)/diffuseR u v ≤
      (diffuseR (u/v) 1-diffuseH (u/v) 1)/diffuseR (u/v) 1 ∧
    (v<1 → 0<diffuseR (u/v) 1-diffuseH (u/v) 1 →
    (diffuseR u v-diffuseH u v)/diffuseR u v <
      (diffuseR (u/v) 1-diffuseH (u/v) 1)/diffuseR (u/v) 1):=by
  have w0:0 ≤ u/v:=div_nonneg u0 v0.le
  have w1:u/v≤1:=(div_le_iff₀ v0).2 (by simpa using uv)
  have d1:1-u/v≤1:=by linarith
  have D0:=diffuse_loss_nonneg_large (u/v) 1 w0 w1 le_rfl d1
  have RP:0<diffuseR (u/v) 1:=by
    rw [diffuse_revealed_large (u/v) 1 w0 w1 le_rfl d1]
    exact reduced_den_pos _ _ le_rfl d1
  have V3:0<v^3:=pow_pos v0 _
  have P:=mul_pos V3 RP
  have E:=small_revealed_dominates u v u0 uv v0 v1
  rw [small_gap_scaling u v u0 uv v0 v1]
  have C:v^3*(diffuseR (u/v) 1-diffuseH (u/v) 1)/(v^3*diffuseR (u/v) 1)=
    (diffuseR (u/v) 1-diffuseH (u/v) 1)/diffuseR (u/v) 1:=by
      rw [mul_div_mul_left _ _ (ne_of_gt V3)]
  constructor
  · rw [←C]
    exact div_le_div_of_nonneg_left (mul_nonneg V3.le D0) P E
  · intro V DP
    rw [←C]
    exact div_lt_div_of_pos_left (mul_pos V3 DP) P (small_revealed_strict u v u0 uv v0 V)

theorem diffuse_zero_gap : diffuseR 0 0-diffuseH 0 0=0:=by
  rw [diffuse_gap_integral 0 0 le_rfl le_rfl]
  calc
    _ = ∫ _ in (0:ℝ)..1,(0:ℝ):=by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hr
      exact gap_kernel_high r 0 0 le_rfl le_rfl hr.1
    _=0:=by simp

theorem diffuse_global_sharp (l u v:ℝ)(lo:lambdaLower<l)(hi:l<lambdaUpper)
    (root:objective l=0)(u0:0 ≤ u)(uv:u ≤ v):
    (diffuseR u v-diffuseH u v)/diffuseR u v ≤ l ∧
    ((diffuseR u v-diffuseH u v)/diffuseR u v=l ↔ u=1-Xcrit l ∧ v=u+Bcrit l):=by
  have lp:0<l:=(by norm_num [lambdaLower] : 0<lambdaLower).trans lo
  obtain ⟨_,_,XP,XL,BN,BL,XB,TX,_,_⟩:=critical_properties l lo.le hi.le
  have witness:(u=1-Xcrit l ∧ v=u+Bcrit l) →
      (diffuseR u v-diffuseH u v)/diffuseR u v=l:=by
    rintro ⟨U,V⟩
    exact (diffuse_reduced_sharp_actual l u v lo hi root u0
      (by linarith only [U,XP]) (by linarith only [U,V,XB])
      (by linarith only [V,BL])).2.mpr ⟨U,V⟩
  have v0:=u0.trans uv
  by_cases V:1≤v
  · by_cases D:1≤v-u
    · have Z:(diffuseR u v-diffuseH u v)/diffuseR u v=0:=by
        rw [diffuse_gap_zero_large_d u v u0 D,sub_self,zero_div]
      refine ⟨(Z ▸ lp.le),⟨fun E=>?_,witness⟩⟩
      exfalso;linarith only [E,Z,lp]
    · have D':v-u≤1:=le_of_not_ge D
      by_cases U:u≤1
      · exact diffuse_reduced_sharp_actual l u v lo hi root u0 U V D'
      · have U':1<u:=lt_of_not_ge U
        have W:1≤v-u+1:=by linarith
        have W':v-u+1-1≤1:=by linarith
        have A:=shift_ratio_large_u u v U'.le uv D'
        have B:=(diffuse_reduced_sharp_actual l 1 (v-u+1) lo hi root
          (by norm_num) le_rfl W W').1
        have S:(diffuseR u v-diffuseH u v)/diffuseR u v<l:=by
          by_cases P:0<diffuseR 1 (v-u+1)-diffuseH 1 (v-u+1)
          · exact (A.2 U' P).trans_le B
          · have N:=diffuse_loss_nonneg_large 1 (v-u+1) (by norm_num) W W W'
            have E:diffuseR 1 (v-u+1)-diffuseH 1 (v-u+1)=0:=le_antisymm (le_of_not_gt P) N
            rw [E,zero_div] at A
            exact A.1.trans_lt lp
        exact ⟨S.le,⟨fun E=>False.elim ((ne_of_lt S) E),witness⟩⟩
  · have V':v<1:=lt_of_not_ge V
    by_cases P:0<v
    · have w0:0≤u/v:=div_nonneg u0 P.le
      have w1:u/v≤1:=(div_le_iff₀ P).2 (by simpa using uv)
      have d1:1-u/v≤1:=by linarith
      have A:=small_ratio_compare u v u0 uv P V'.le
      have B:=(diffuse_reduced_sharp_actual l (u/v) 1 lo hi root w0 w1 le_rfl d1).1
      have S:(diffuseR u v-diffuseH u v)/diffuseR u v<l:=by
        by_cases Q:0<diffuseR (u/v) 1-diffuseH (u/v) 1
        · exact (A.2 V' Q).trans_le B
        · have N:=diffuse_loss_nonneg_large (u/v) 1 w0 w1 le_rfl d1
          have E:diffuseR (u/v) 1-diffuseH (u/v) 1=0:=le_antisymm (le_of_not_gt Q) N
          rw [E,zero_div] at A
          exact A.1.trans_lt lp
      exact ⟨S.le,⟨fun E=>False.elim ((ne_of_lt S) E),witness⟩⟩
    · have V0:v=0:=le_antisymm (le_of_not_gt P) v0
      have U0:u=0:=by linarith
      rw [U0,V0,diffuse_zero_gap,zero_div]
      exact ⟨lp.le,⟨fun E=>False.elim ((ne_of_lt lp) E),fun E=>by
        have H:=witness ⟨by simpa [U0] using E.1,by simpa [U0,V0] using E.2⟩
        simpa [U0,V0,diffuse_zero_gap] using H⟩⟩

theorem diffuse_sharp_attained (l:ℝ)(lo:lambdaLower<l)(hi:l<lambdaUpper)(root:objective l=0):
    ∃u v:ℝ,0≤u ∧ u≤v ∧ (diffuseR u v-diffuseH u v)/diffuseR u v=l:=by
  obtain ⟨_,_,_,XL,BN,_,_,_,_,_⟩:=critical_properties l lo.le hi.le
  let u:=1-Xcrit l
  let v:=u+Bcrit l
  have U:0≤u:=sub_nonneg.mpr XL
  have V:u≤v:=le_add_of_nonneg_right BN
  exact ⟨u,v,U,V,(diffuse_global_sharp l u v lo hi root U V).2.mpr ⟨rfl,rfl⟩⟩

theorem diffuse_exact_max :
    ∃l:ℝ,lambdaLower<l ∧ l<lambdaUpper ∧ objective l=0 ∧
      (∀u v:ℝ,0≤u→u≤v→
        (diffuseR u v-diffuseH u v)/diffuseR u v≤l ∧
        ((diffuseR u v-diffuseH u v)/diffuseR u v=l ↔ u=1-Xcrit l ∧ v=u+Bcrit l)) ∧
      ∃u v:ℝ,0≤u ∧ u≤v ∧ (diffuseR u v-diffuseH u v)/diffuseR u v=l:=by
  obtain ⟨l,lo,hi,R⟩:=root_exists
  exact ⟨l,lo,hi,R,(fun u v=>diffuse_global_sharp l u v lo hi R),
    diffuse_sharp_attained l lo hi R⟩

#print axioms small_ratio_compare
#print axioms diffuse_global_sharp
#print axioms diffuse_sharp_attained
#print axioms diffuse_exact_max
end
end MathProofs.DiffuseTwoSure
