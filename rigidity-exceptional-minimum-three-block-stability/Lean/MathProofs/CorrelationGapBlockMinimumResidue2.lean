import MathProofs.CorrelationGapBlockMinimumGrid
namespace MathProofs.CorrelationGapBlockMinimumGrid
namespace R2
noncomputable section
set_option maxHeartbeats 0
def den (m:ℝ):ℝ:=9*m + 4
def an (m:ℝ):ℝ:=-m^2*(m + 6)*(3*m + 2)
def bn (m:ℝ):ℝ:=-m*(m^2 - 8*m - 4)
def cn (m:ℝ):ℝ:=-4*m*(m + 1)
def dn (m:ℝ):ℝ:=m*(9*m + 4)
def a (m:ℝ):ℝ:=an m/den m
def b (m:ℝ):ℝ:=bn m/den m
def c (m:ℝ):ℝ:=cn m/den m
def d (m:ℝ):ℝ:=dn m/den m
def scaled (m x y z:ℝ):ℝ:=den m*(x*y*z)-an m-bn m*(x+y+z)-cn m*(x*x+y*y+z*z)-dn m*(x*y+y*z+z*x)
theorem scale_eq (m x y z:ℝ)(h:den m≠ 0):den m*residual (a m) (b m) (c m) (d m) x y z=scaled m x y z:=by
  unfold residual a b c d scaled;field_simp [h] <;> ring
theorem den_pos (m:ℝ)(hm:2≤ m):0< den m:=by
  let u:=m-2
  have hu:0≤ u:=by dsimp [u];linarith
  have E:den m=(9*u + 22):=by simp only [den,an,bn,cn,dn];dsimp [u];ring
  rw [E]
  positivity
theorem cn_nonpos (m:ℝ)(hm:2≤ m):0≤-cn m:=by
  let u:=m-2
  have hu:0≤ u:=by dsimp [u];linarith
  have E:-cn m=(4*u^2 + 20*u + 24):=by simp only [den,an,bn,cn,dn];dsimp [u];ring
  rw [E]
  positivity
theorem dn_pos (m:ℝ)(hm:2≤ m):0< dn m:=by
  let u:=m-2
  have hu:0≤ u:=by dsimp [u];linarith
  have E:dn m=(9*u^2 + 40*u + 44):=by simp only [den,an,bn,cn,dn];dsimp [u];ring
  rw [E]
  positivity
theorem threshold_num_pos (m:ℝ)(hm:2≤ m):0< dn m-2*cn m:=by
  let u:=m-2
  have hu:0≤ u:=by dsimp [u];linarith
  have E:dn m-2*cn m=(17*u^2 + 80*u + 92):=by simp only [den,an,bn,cn,dn];dsimp [u];ring
  rw [E]
  positivity
theorem end_num_pos (m:ℝ)(hm:2≤ m):0< den m*(3*m+2)^2-bn m-2*dn m*(3*m+2):=by
  let u:=m-2
  have hu:0≤ u:=by dsimp [u];linarith
  have E:den m*(3*m+2)^2-bn m-2*dn m*(3*m+2)=(28*u^3 + 244*u^2 + 704*u + 672):=by simp only [den,an,bn,cn,dn];dsimp [u];ring
  rw [E]
  positivity
theorem scaled_to_residual (m x y z:ℝ)(hm:2≤ m)(h:0≤ scaled m x y z):
    0≤ residual (a m) (b m) (c m) (d m) x y z:=by
  apply nonneg_of_mul_nonneg_right _ (den_pos m hm)
  rw [scale_eq m x y z (den_pos m hm).ne']
  exact h
theorem c_nonpos (m:ℝ)(hm:2≤ m):c m≤ 0:=by
  unfold c;apply div_nonpos_of_nonpos_of_nonneg _ (den_pos m hm).le
  have H:=cn_nonpos m hm;linarith
theorem d_pos (m:ℝ)(hm:2≤ m):0< d m:=div_pos (dn_pos m hm) (den_pos m hm)
theorem threshold_pos (m:ℝ)(hm:2≤ m):0< d m-2*c m:=by
  have hp:=den_pos m hm
  have E:den m*(d m-2*c m)=dn m-2*cn m:=by unfold d c;field_simp [hp.ne'] <;> ring
  have T:=threshold_num_pos m hm
  exact pos_of_mul_pos_right (E.symm ▸ T) hp.le
theorem end_pos (m:ℝ)(hm:2≤ m):0<(3*m+2)^2-b m-2*d m*(3*m+2):=by
  have hp:=den_pos m hm
  have E:den m*((3*m+2)^2-b m-2*d m*(3*m+2))=den m*(3*m+2)^2-bn m-2*dn m*(3*m+2):=by unfold b d;field_simp [hp.ne'] <;> ring
  have T:=end_num_pos m hm
  exact pos_of_mul_pos_right (E.symm ▸ T) hp.le
theorem face_eq (m k:ℝ):scaled m 0 k k=-m*(k - 3*m - 2)*(k*m - 4*k + m^2 + 6*m):=by unfold scaled den an bn cn dn;ring
theorem face_nonneg (m k:ℕ)(hm:2≤ m)(hk:k≤ 3*m+2):0≤ scaled m 0 k k:=by
  have M:2≤(m:ℝ):=by exact_mod_cast hm
  have K:(k:ℝ)≤ 3*(m:ℝ)+2:=by exact_mod_cast hk
  rw [face_eq]
  have A:0≤ 3*(m:ℝ)+2-k:=by linarith
  have B:0≤(k:ℝ)*m-4*k+(m:ℝ)^2+6*m:=by
    by_cases H:4≤ m
    · have Hreal : (4:ℝ) ≤ m := by exact_mod_cast H
      have C:0≤(m:ℝ)-4:=by linarith
      nlinarith [mul_nonneg (Nat.cast_nonneg k) C,sq_nonneg (m:ℝ)]
    · interval_cases m
      · have KR : (k:ℝ) ≤ 8 := by exact_mod_cast (show k ≤ 8 by omega)
        norm_num
        linarith only [KR]
      · have KR : (k:ℝ) ≤ 11 := by exact_mod_cast (show k ≤ 11 by omega)
        norm_num
        linarith only [KR]
  have C:0≤(m:ℝ)*(3*m+2-k)*((k:ℝ)*m-4*k+(m:ℝ)^2+6*m):=by positivity
  convert C using 1 <;> ring
def diag0 (m k:ℝ):ℝ:=scaled m k k k
theorem diag0_high_exact (u:ℝ)(hu:0≤ u):0≤ diag0 (u+2) (u+2-0):=by
  have E:diag0 (u+2) (u+2-0)=(0):=by unfold diag0 scaled den an bn cn dn;ring
  rw [E] <;> norm_num
theorem diag0_high_above (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ diag0 (u+2) (u+2-0+1+t):=by
  have E:diag0 (u+2) (u+2-0+1+t)=(9*t^3*u + 22*t^3 + 12*t^2*u^2 + 87*t^2*u + 138*t^2 + 12*t*u^2 + 87*t*u + 138*t + 9*u + 22):=by unfold diag0 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag0_low_pos (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ diag0 (u+1+t+1+0) (u+1):=by
  have E:diag0 (u+1+t+1+0) (u+1)=(3*t^4 + 15*t^3*u + 47*t^3 + 12*t^2*u^2 + 105*t^2*u + 183*t^2 + 36*t*u^2 + 201*t*u + 261*t + 24*u^2 + 111*u + 122):=by unfold diag0 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag0_low_zero (u:ℝ)(hu:0≤ u):0≤ diag0 (u+2) (0):=by
  have E:diag0 (u+2) (0)=(3*u^4 + 44*u^3 + 204*u^2 + 384*u + 256):=by unfold diag0 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag0_nonneg (m k:ℕ)(hm:2≤ m):0≤ diag0 m k:=by
  have M:2≤(m:ℝ):=by exact_mod_cast hm
  have U:0≤(m:ℝ)-2:=by linarith
  by_cases H:k+0=m
  · have E:(k:ℝ)+0=m:=by exact_mod_cast H
    have T:=diag0_high_exact ((m:ℝ)-2) U
    convert T using 1 <;> congr 1 <;> linarith
  · by_cases H':m< k+0
    · have E:(m:ℝ)+1≤(k:ℝ)+0:=by exact_mod_cast (show m+1≤ k+0 by omega)
      have V:0≤(k:ℝ)-m+0-1:=by linarith
      have T:=diag0_high_above ((m:ℝ)-2) ((k:ℝ)-m+0-1) U V
      convert T using 1 <;> congr 1 <;> linarith
    · by_cases K:k=0
      · subst k;simpa using diag0_low_zero ((m:ℝ)-2) U
      · have K':1≤(k:ℝ):=by exact_mod_cast (show 1≤ k by omega)
        have E:(k:ℝ)+1+0≤ m:=by exact_mod_cast (show k+1+0≤ m by omega)
        have V:0≤(k:ℝ)-1:=by linarith
        have W:0≤(m:ℝ)-k-1-0:=by linarith
        have T:=diag0_low_pos ((k:ℝ)-1) ((m:ℝ)-k-1-0) V W
        convert T using 1 <;> congr 1 <;> linarith
def diag1 (m k:ℝ):ℝ:=scaled m k k (k+1)
theorem diag1_high_exact (u:ℝ)(hu:0≤ u):0≤ diag1 (u+2) (u+2-0):=by
  have E:diag1 (u+2) (u+2-0)=(0):=by unfold diag1 scaled den an bn cn dn;ring
  rw [E] <;> norm_num
theorem diag1_high_above (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ diag1 (u+2) (u+2-0+1+t):=by
  have E:diag1 (u+2) (u+2-0+1+t)=(9*t^3*u + 22*t^3 + 12*t^2*u^2 + 96*t^2*u + 160*t^2 + 20*t*u^2 + 145*t*u + 230*t + 8*u^2 + 58*u + 92):=by unfold diag1 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag1_low_pos (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ diag1 (u+1+t+1+0) (u+1):=by
  have E:diag1 (u+1+t+1+0) (u+1)=(3*t^4 + 15*t^3*u + 48*t^3 + 12*t^2*u^2 + 98*t^2*u + 175*t^2 + 28*t*u^2 + 163*t*u + 226*t + 16*u^2 + 80*u + 96):=by unfold diag1 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag1_low_zero (u:ℝ)(hu:0≤ u):0≤ diag1 (u+2) (0):=by
  have E:diag1 (u+2) (0)=(3*u^4 + 45*u^3 + 206*u^2 + 380*u + 248):=by unfold diag1 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag1_nonneg (m k:ℕ)(hm:2≤ m):0≤ diag1 m k:=by
  have M:2≤(m:ℝ):=by exact_mod_cast hm
  have U:0≤(m:ℝ)-2:=by linarith
  by_cases H:k+0=m
  · have E:(k:ℝ)+0=m:=by exact_mod_cast H
    have T:=diag1_high_exact ((m:ℝ)-2) U
    convert T using 1 <;> congr 1 <;> linarith
  · by_cases H':m< k+0
    · have E:(m:ℝ)+1≤(k:ℝ)+0:=by exact_mod_cast (show m+1≤ k+0 by omega)
      have V:0≤(k:ℝ)-m+0-1:=by linarith
      have T:=diag1_high_above ((m:ℝ)-2) ((k:ℝ)-m+0-1) U V
      convert T using 1 <;> congr 1 <;> linarith
    · by_cases K:k=0
      · subst k;simpa using diag1_low_zero ((m:ℝ)-2) U
      · have K':1≤(k:ℝ):=by exact_mod_cast (show 1≤ k by omega)
        have E:(k:ℝ)+1+0≤ m:=by exact_mod_cast (show k+1+0≤ m by omega)
        have V:0≤(k:ℝ)-1:=by linarith
        have W:0≤(m:ℝ)-k-1-0:=by linarith
        have T:=diag1_low_pos ((k:ℝ)-1) ((m:ℝ)-k-1-0) V W
        convert T using 1 <;> congr 1 <;> linarith
def diag2 (m k:ℝ):ℝ:=scaled m k (k+1) (k+1)
theorem diag2_high_exact (u:ℝ)(hu:0≤ u):0≤ diag2 (u+2) (u+2-0):=by
  have E:diag2 (u+2) (u+2-0)=(0):=by unfold diag2 scaled den an bn cn dn;ring
  rw [E] <;> norm_num
theorem diag2_high_above (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ diag2 (u+2) (u+2-0+1+t):=by
  have E:diag2 (u+2) (u+2-0+1+t)=(9*t^3*u + 22*t^3 + 12*t^2*u^2 + 105*t^2*u + 182*t^2 + 28*t*u^2 + 212*t*u + 344*t + 16*u^2 + 116*u + 184):=by unfold diag2 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag2_low_pos (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ diag2 (u+1+t+1+0) (u+1):=by
  have E:diag2 (u+1+t+1+0) (u+1)=(3*t^4 + 15*t^3*u + 49*t^3 + 12*t^2*u^2 + 91*t^2*u + 158*t^2 + 20*t*u^2 + 116*t*u + 160*t + 8*u^2 + 40*u + 48):=by unfold diag2 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag2_low_zero (u:ℝ)(hu:0≤ u):0≤ diag2 (u+2) (0):=by
  have E:diag2 (u+2) (0)=(3*u^4 + 46*u^3 + 199*u^2 + 336*u + 196):=by unfold diag2 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag2_nonneg (m k:ℕ)(hm:2≤ m):0≤ diag2 m k:=by
  have M:2≤(m:ℝ):=by exact_mod_cast hm
  have U:0≤(m:ℝ)-2:=by linarith
  by_cases H:k+0=m
  · have E:(k:ℝ)+0=m:=by exact_mod_cast H
    have T:=diag2_high_exact ((m:ℝ)-2) U
    convert T using 1 <;> congr 1 <;> linarith
  · by_cases H':m< k+0
    · have E:(m:ℝ)+1≤(k:ℝ)+0:=by exact_mod_cast (show m+1≤ k+0 by omega)
      have V:0≤(k:ℝ)-m+0-1:=by linarith
      have T:=diag2_high_above ((m:ℝ)-2) ((k:ℝ)-m+0-1) U V
      convert T using 1 <;> congr 1 <;> linarith
    · by_cases K:k=0
      · subst k;simpa using diag2_low_zero ((m:ℝ)-2) U
      · have K':1≤(k:ℝ):=by exact_mod_cast (show 1≤ k by omega)
        have E:(k:ℝ)+1+0≤ m:=by exact_mod_cast (show k+1+0≤ m by omega)
        have V:0≤(k:ℝ)-1:=by linarith
        have W:0≤(m:ℝ)-k-1-0:=by linarith
        have T:=diag2_low_pos ((k:ℝ)-1) ((m:ℝ)-k-1-0) V W
        convert T using 1 <;> congr 1 <;> linarith
theorem all_grid (m i j k:ℕ)(hm:2≤ m)(ij:i≤ j)(jk:j≤ k)(kL:k≤ 3*m+2):
    0≤ residual (a m) (b m) (c m) (d m) i j k:=by
  have M:2≤(m:ℝ):=by exact_mod_cast hm
  apply grid_reduction (3*m+2) (a m) (b m) (c m) (d m) (c_nonpos m M) (d_pos m M) (threshold_pos m M)
  · push_cast;exact end_pos m M
  · intro l hl;exact scaled_to_residual m 0 l l M (face_nonneg m l hm hl)
  · intro x y z xy yz zL small
    apply scaled_to_residual m x y z M
    have E:z=x∨z=x+1:=by omega
    rcases E with E|E
    · have F:y=x:=by omega
      subst y
      subst z
      exact diag0_nonneg m x hm
    · subst z
      have F:y=x∨y=x+1:=by omega
      rcases F with F|F <;> subst y <;> push_cast
      · exact diag1_nonneg m x hm
      · exact diag2_nonneg m x hm
  · exact ij
  · exact jk
  · exact kL
#print axioms all_grid
end
end R2
end MathProofs.CorrelationGapBlockMinimumGrid
