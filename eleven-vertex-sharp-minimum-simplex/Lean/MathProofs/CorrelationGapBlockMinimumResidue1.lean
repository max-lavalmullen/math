import MathProofs.CorrelationGapBlockMinimumGrid
namespace MathProofs.CorrelationGapBlockMinimumGrid
namespace R1
noncomputable section
set_option maxHeartbeats 0
def den (m:ℝ):ℝ:=(3*m - 1)*(6*m + 3)
def an (m:ℝ):ℝ:=-6*m^3*(m + 1)*(3*m + 1)
def bn (m:ℝ):ℝ:=m^2*(m + 1)*(6*m + 1)
def cn (m:ℝ):ℝ:=-4*m^2*(2*m + 1)
def dn (m:ℝ):ℝ:=2*m^2*(7*m + 3)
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
  have E:den m=(18*u^2 + 75*u + 75):=by simp only [den,an,bn,cn,dn];dsimp [u];ring
  rw [E]
  positivity
theorem cn_nonpos (m:ℝ)(hm:2≤ m):0≤-cn m:=by
  let u:=m-2
  have hu:0≤ u:=by dsimp [u];linarith
  have E:-cn m=(8*u^3 + 52*u^2 + 112*u + 80):=by simp only [den,an,bn,cn,dn];dsimp [u];ring
  rw [E]
  positivity
theorem dn_pos (m:ℝ)(hm:2≤ m):0< dn m:=by
  let u:=m-2
  have hu:0≤ u:=by dsimp [u];linarith
  have E:dn m=(14*u^3 + 90*u^2 + 192*u + 136):=by simp only [den,an,bn,cn,dn];dsimp [u];ring
  rw [E]
  positivity
theorem threshold_num_pos (m:ℝ)(hm:2≤ m):0< dn m-2*cn m:=by
  let u:=m-2
  have hu:0≤ u:=by dsimp [u];linarith
  have E:dn m-2*cn m=(30*u^3 + 194*u^2 + 416*u + 296):=by simp only [den,an,bn,cn,dn];dsimp [u];ring
  rw [E]
  positivity
theorem end_num_pos (m:ℝ)(hm:2≤ m):0< den m*(3*m+1)^2-bn m-2*dn m*(3*m+1):=by
  let u:=m-2
  have hu:0≤ u:=by dsimp [u];linarith
  have E:den m*(3*m+1)^2-bn m-2*dn m*(3*m+1)=(72*u^4 + 640*u^3 + 2108*u^2 + 3041*u + 1615):=by simp only [den,an,bn,cn,dn];dsimp [u];ring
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
theorem end_pos (m:ℝ)(hm:2≤ m):0<(3*m+1)^2-b m-2*d m*(3*m+1):=by
  have hp:=den_pos m hm
  have E:den m*((3*m+1)^2-b m-2*d m*(3*m+1))=den m*(3*m+1)^2-bn m-2*dn m*(3*m+1):=by unfold b d;field_simp [hp.ne'] <;> ring
  have T:=end_num_pos m hm
  exact pos_of_mul_pos_right (E.symm ▸ T) hp.le
theorem face_eq (m k:ℝ):scaled m 0 k k=2*m^2*(k - 3*m)*(m + 1)*(k - 3*m - 1):=by unfold scaled den an bn cn dn;ring
theorem face_nonneg (m k:ℕ)(hm:2≤ m)(hk:k≤ 3*m+1):0≤ scaled m 0 k k:=by
  have M:2≤(m:ℝ):=by exact_mod_cast hm
  have K:(k:ℝ)≤ 3*(m:ℝ)+1:=by exact_mod_cast hk
  rw [face_eq]
  by_cases H:k=3*m+1
  · have H':(k:ℝ)=3*(m:ℝ)+1:=by exact_mod_cast H
    rw [H'];ring_nf <;> norm_num
  · have H':(k:ℝ)+1≤ 3*(m:ℝ)+1:=by exact_mod_cast (show k+1≤ 3*m+1 by omega)
    have P:0≤(m:ℝ)-1:=by linarith
    have A:(k:ℝ)-3*m-1≤ 0:=by linarith
    have B:(k:ℝ)-3*m-1+1≤ 0:=by linarith
    have C:0≤((k:ℝ)-3*m-1)*((k:ℝ)-3*m-1+1):=mul_nonneg_of_nonpos_of_nonpos A B
    have D:0≤ 2*(m:ℝ)^2*(m+1)*(((k:ℝ)-3*m-1)*((k:ℝ)-3*m-1+1)):=by positivity
    convert D using 1 <;> ring
def diag0 (m k:ℝ):ℝ:=scaled m k k k
theorem diag0_high_exact (u:ℝ)(hu:0≤ u):0≤ diag0 (u+2) (u+2-0):=by
  have E:diag0 (u+2) (u+2-0)=(0):=by unfold diag0 scaled den an bn cn dn;ring
  rw [E] <;> norm_num
theorem diag0_high_above (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ diag0 (u+2) (u+2-0+1+t):=by
  have E:diag0 (u+2) (u+2-0+1+t)=(18*t^3*u^2 + 75*t^3*u + 75*t^3 + 36*t^2*u^3 + 273*t^2*u^2 + 660*t^2*u + 507*t^2 + 48*t*u^3 + 336*t*u^2 + 759*t*u + 549*t + 12*u^3 + 81*u^2 + 174*u + 117):=by unfold diag0 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag0_low_pos (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ diag0 (u+1+t+1+0) (u+1):=by
  have E:diag0 (u+1+t+1+0) (u+1)=(18*t^5 + 72*t^4*u + 186*t^4 + 90*t^3*u^2 + 543*t^3*u + 735*t^3 + 36*t^2*u^3 + 453*t^2*u^2 + 1470*t^2*u + 1395*t^2 + 96*t*u^3 + 720*t*u^2 + 1695*t*u + 1275*t + 60*u^3 + 357*u^2 + 696*u + 447):=by unfold diag0 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag0_low_zero (u:ℝ)(hu:0≤ u):0≤ diag0 (u+2) (0):=by
  have E:diag0 (u+2) (0)=(18*u^5 + 204*u^4 + 918*u^3 + 2052*u^2 + 2280*u + 1008):=by unfold diag0 scaled den an bn cn dn;ring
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
  have E:diag1 (u+2) (u+2-0+1+t)=(18*t^3*u^2 + 75*t^3*u + 75*t^3 + 36*t^2*u^3 + 291*t^2*u^2 + 735*t^2*u + 582*t^2 + 72*t*u^3 + 518*t*u^2 + 1199*t*u + 887*t + 36*u^3 + 245*u^2 + 539*u + 380):=by unfold diag1 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag1_low_pos (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ diag1 (u+1+t+1+0) (u+1):=by
  have E:diag1 (u+1+t+1+0) (u+1)=(18*t^5 + 72*t^4*u + 180*t^4 + 90*t^3*u^2 + 507*t^3*u + 676*t^3 + 36*t^2*u^3 + 399*t^2*u^2 + 1253*t^2*u + 1202*t^2 + 72*t*u^3 + 538*t*u^2 + 1299*t*u + 1022*t + 36*u^3 + 229*u^2 + 481*u + 334):=by unfold diag1 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag1_low_zero (u:ℝ)(hu:0≤ u):0≤ diag1 (u+2) (0):=by
  have E:diag1 (u+2) (0)=(18*u^5 + 198*u^4 + 871*u^3 + 1917*u^2 + 2112*u + 932):=by unfold diag1 scaled den an bn cn dn;ring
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
  have E:diag2 (u+2) (u+2-0)=(4*u^3 + 21*u^2 + 33*u + 14):=by unfold diag2 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag2_high_above (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ diag2 (u+2) (u+2-0+1+t):=by
  have E:diag2 (u+2) (u+2-0+1+t)=(18*t^3*u^2 + 75*t^3*u + 75*t^3 + 36*t^2*u^3 + 309*t^2*u^2 + 810*t^2*u + 657*t^2 + 96*t*u^3 + 718*t*u^2 + 1714*t*u + 1300*t + 64*u^3 + 448*u^2 + 1012*u + 732):=by unfold diag2 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag2_low_pos (u t:ℝ)(hu:0≤ u)(ht:0≤ t):0≤ diag2 (u+1+t+1+0) (u+1):=by
  have E:diag2 (u+1+t+1+0) (u+1)=(18*t^5 + 72*t^4*u + 174*t^4 + 90*t^3*u^2 + 471*t^3*u + 603*t^3 + 36*t^2*u^3 + 345*t^2*u^2 + 1012*t^2*u + 937*t^2 + 48*t*u^3 + 350*t*u^2 + 834*t*u + 652*t + 16*u^3 + 104*u^2 + 224*u + 160):=by unfold diag2 scaled den an bn cn dn;ring
  rw [E]
  positivity
theorem diag2_low_zero (u:ℝ)(hu:0≤ u):0≤ diag2 (u+2) (0):=by
  have E:diag2 (u+2) (0)=(18*u^5 + 192*u^4 + 810*u^3 + 1692*u^2 + 1752*u + 720):=by unfold diag2 scaled den an bn cn dn;ring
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
theorem all_grid (m i j k:ℕ)(hm:2≤ m)(ij:i≤ j)(jk:j≤ k)(kL:k≤ 3*m+1):
    0≤ residual (a m) (b m) (c m) (d m) i j k:=by
  have M:2≤(m:ℝ):=by exact_mod_cast hm
  apply grid_reduction (3*m+1) (a m) (b m) (c m) (d m) (c_nonpos m M) (d_pos m M) (threshold_pos m M)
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
end R1
end MathProofs.CorrelationGapBlockMinimumGrid
