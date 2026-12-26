import MathProofs.CorrelationGapBlockMinimumStrict1
import MathProofs.CorrelationGapBlockMinimumZeroShape
namespace MathProofs.CorrelationGapBlockMinimumGrid.R1
noncomputable section
set_option maxHeartbeats 0

theorem face_zero_only (m k:ℕ)(hm:2≤ m)(hk:k≤ 3*m+1)(h:scaled m 0 k k=0):
    k+1=3*m+1∨k=3*m+1:=by
  have M:2≤(m:ℝ):=by exact_mod_cast hm
  have K:(k:ℝ)≤ 3*(m:ℝ)+1:=by exact_mod_cast hk
  rw [face_eq] at h
  by_contra H
  have HN:k+2≤ 3*m+1:=by omega
  have HR:(k:ℝ)+2≤ 3*(m:ℝ)+1:=by exact_mod_cast HN
  have P:0<((3*(m:ℝ)+1-k)*(3*m+1-k-1)):=mul_pos (by linarith) (by linarith)
  have mm:0<(m:ℝ)+1:=by linarith
  have T:0<2*(m:ℝ)^2*(m+1)*((3*(m:ℝ)+1-k)*(3*m+1-k-1)):=by positivity
  nlinarith only [T,h]

theorem all_zero_contact (m x y z:ℕ)(hm:2≤ m)(xy:x≤ y)(yz:y≤ z)(zL:z≤ 3*m+1)
    (h:residual (a m) (b m) (c m) (d m) x y z=0):
    (x=0∧y=3*m∧z=y)∨(x=0∧y=3*m+1∧z=y)∨(x=m∧y=m∧z=m)∨(x=m∧y=m∧z=m+1):=by
  have M:2≤(m:ℝ):=by exact_mod_cast hm
  have T:=grid_zero_shape (3*m+1) (a m) (b m) (c m) (d m)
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
        exact (diag2_no_zero m x hm D).elim

#print axioms all_zero_contact
#print axioms face_zero_only
end
end MathProofs.CorrelationGapBlockMinimumGrid.R1
