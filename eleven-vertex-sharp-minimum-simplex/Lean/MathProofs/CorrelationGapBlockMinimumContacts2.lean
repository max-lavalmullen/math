import MathProofs.CorrelationGapBlockMinimumStrict2
import MathProofs.CorrelationGapBlockMinimumZeroShape
namespace MathProofs.CorrelationGapBlockMinimumGrid.R2
noncomputable section
set_option maxHeartbeats 0

theorem face_zero_only (m k:ℕ)(hm:2≤ m)(hk:k≤ 3*m+2)(h:scaled m 0 k k=0):
    k=3*m+2:=by
  have M:2≤(m:ℝ):=by exact_mod_cast hm
  have K:(k:ℝ)≤ 3*(m:ℝ)+2:=by exact_mod_cast hk
  rw [face_eq] at h
  by_contra Hneq
  have Kstrict:k< 3*m+2:=by omega
  have B:0<(k:ℝ)*m-4*k+(m:ℝ)^2+6*m:=by
    by_cases H:4≤ m
    · have Hreal : (4:ℝ) ≤ m := by exact_mod_cast H
      have C:0≤(m:ℝ)-4:=by linarith
      nlinarith [mul_nonneg (Nat.cast_nonneg k) C,sq_nonneg (m:ℝ)]
    · interval_cases m
      · have KR : (k:ℝ) ≤ 7 := by exact_mod_cast (show k ≤ 7 by omega)
        norm_num
        linarith only [KR]
      · have KR : (k:ℝ) ≤ 11 := by exact_mod_cast (show k ≤ 11 by omega)
        norm_num
        linarith only [KR]
  have F:(k:ℝ)-3*m-2=0:=by
    rcases mul_eq_zero.mp h with H|H
    · rcases mul_eq_zero.mp H with H|H
      · exfalso;linarith
      · exact H
    · exfalso;linarith
  apply Hneq
  exact_mod_cast (show (k:ℝ)=3*m+2 by linarith)

theorem all_zero_contact (m x y z:ℕ)(hm:2≤ m)(xy:x≤ y)(yz:y≤ z)(zL:z≤ 3*m+2)
    (h:residual (a m) (b m) (c m) (d m) x y z=0):
    (x=0∧y=3*m+2∧z=y)∨(x=m∧y=m∧z=m)∨(x=m∧y=m∧z=m+1)∨(x=m∧y=m+1∧z=m+1):=by
  have M:2≤(m:ℝ):=by exact_mod_cast hm
  have T:=grid_zero_shape (3*m+2) (a m) (b m) (c m) (d m)
    (c_nonpos m M) (d_pos m M) (threshold_pos m M)
    (by push_cast;exact end_pos m M) (fun i j k ij jk kL=>all_grid m i j k hm ij jk kL)
    x y z xy yz zL h
  have H:scaled m x y z=0:=by
    rw [←scale_eq m x y z (den_pos m M).ne',h,mul_zero]
  rcases T with ⟨X,Y⟩|G
  · subst x
    subst z
    have B:=face_zero_only m y hm zL (by simpa using H)
    omega
  · by_cases Z:z=x
    · have Y:y=x:=by omega
      subst y
      subst z
      have D:diag0 m x=0:=H
      have E:=diag0_zero_only m x hm D
      omega
    · have Z':z=x+1:=by omega
      subst z
      by_cases Y:y=x
      · subst y
        have D:diag1 m x=0:=by unfold diag1;push_cast at H;exact H
        have E:=diag1_zero_only m x hm D
        omega
      · have Y':y=x+1:=by omega
        subst y
        have D:diag2 m x=0:=by unfold diag2;push_cast at H;exact H
        have E:=diag2_zero_only m x hm D
        omega

#print axioms all_zero_contact
#print axioms face_zero_only
end
end MathProofs.CorrelationGapBlockMinimumGrid.R2
