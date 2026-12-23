import MathProofs.OrderValueManySureFinite.ManySureFiniteRelease
namespace ManySure
noncomputable section

def limiting (b y : ℝ) : ℝ := b*y*(2-y)/(1+(1+b)*y+(3/2:ℝ)*b*y^2)
def ys : ℝ := (2-2*c)/(3*c+2)

theorem limiting_denom_pos (b y : ℝ) (hb : 0≤b) (hy : 0≤y) :
    0<1+(1+b)*y+(3/2:ℝ)*b*y^2 := by positivity

theorem limiting_increment (b y : ℝ) (hb : 0≤b) (hb1 : b≤1) (hy : 0≤y) (hy1 : y≤1) :
    limiting 1 y-limiting b y =
      (1-b)*y*(2-y)*(1+y)/((1+2*y+(3/2:ℝ)*y^2)*(1+(1+b)*y+(3/2:ℝ)*b*y^2)) := by
  unfold limiting
  have P:=limiting_denom_pos b y hb hy
  have Q : 0<1+(1+(1:ℝ))*y+(3/2:ℝ)*1*y^2 := limiting_denom_pos 1 y (by norm_num) hy
  have Q' : 0<1+2*y+(3/2:ℝ)*y^2 := by linarith
  field_simp [P.ne',Q.ne',Q'.ne']
  <;> ring

theorem limit_one_exact_gap (y : ℝ) (hy : 0≤y) :
    c-limiting 1 y=(3*c+2)/2*(y-ys)^2/(1+2*y+(3/2:ℝ)*y^2) := by
  have cp:=c_properties
  have D : 0<3*c+2 := by linarith [cp.1]
  have Q : 0<1+(1+(1:ℝ))*y+(3/2:ℝ)*1*y^2 := limiting_denom_pos 1 y (by norm_num) hy
  have Q' : 0<1+2*y+(3/2:ℝ)*y^2 := by linarith
  have G : (3*c+2)*ys=2-2*c := by unfold ys;field_simp [D.ne']
  have disc : (2-2*c)^2=2*c*(3*c+2) := by nlinarith only [cp.2.2]
  have H : (3*c+2)*ys^2=2*c := by
    apply mul_left_cancel₀ D.ne'
    calc
      _ = ((3*c+2)*ys)^2 := by ring
      _ = _ := by rw [G,disc];ring
  have E : c*(1+2*y+(3/2:ℝ)*y^2)-y*(2-y)=(3*c+2)/2*(y-ys)^2 := by
    nlinarith only [H,congrArg (fun z=>z*y) G]
  unfold limiting
  rw [show (1:ℝ)+1=2 by norm_num]
  simp only [one_mul]
  rw [←E]
  field_simp [Q'.ne']
  <;> ring

theorem diagonal_below_point31 (m r : ℕ) (hr : r<m) (y : ℝ) (hy0 : 0≤y) (hy1 : y≤1) :
    (diagQ m r).val y≤(31/100:ℝ) := by
  have M : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have A:=α_nonneg (r+1)
  have B:=α_le_one (r+1)
  have F:=E_nonneg (r+1)
  have Tle : T m (r+1)≤(m:ℝ) := by unfold T; nlinarith [mul_le_mul_of_nonneg_left B M.le]
  have Y : 0≤1-y := by linarith
  have Q:=diagQ_valid m r hr
  unfold Quad.val
  apply (div_le_iff₀ (Quad.dpos _ Q y hy0)).2
  unfold Quad.qn Quad.qd diagQ
  dsimp only
  have N : 2*T m (r+1)*y-2*T m (r+1)*y^2≤(m:ℝ)*(2*y*(1-y)) := by
    have H:=mul_le_mul_of_nonneg_right Tle (show 0≤2*y*(1-y) by positivity)
    nlinarith only [H]
  have D : (m:ℝ)*(1+y+y^2)≤(m:ℝ)+2+(2*((m:ℝ)+1)-(m:ℝ)*α (r+1))*y+
      (m:ℝ)*α (r+1)*y^2 := by
    have H:=mul_nonneg (mul_nonneg M.le (sub_nonneg.mpr B)) (show 0≤y*(1-y) by positivity)
    nlinarith only [H,hy0]
  have G : 2*y*(1-y)≤(31/100:ℝ)*(1+y+y^2) := by
    nlinarith [sq_nonneg (462*y-169)]
  have GG:=mul_le_mul_of_nonneg_left G M.le
  nlinarith only [N,D,GG]

#print axioms limiting_increment
#print axioms limit_one_exact_gap
#print axioms diagonal_below_point31
end
end ManySure

namespace ManySure
noncomputable section

theorem breakpoint_limiting_upper (m r l : ℕ) (hr : r<m) (hl : l≤r+1) (y : ℝ)
    (hy0 : 0≤y) (hy1 : y≤1) :
    (bpQ m r l).val y≤limiting (α l) y := by
  let b:=α l
  let a:=α (r+1)
  have b0 : 0≤b := α_nonneg _
  have a0 : 0≤a := α_nonneg _
  have a1 : a≤1 := α_le_one _
  have M : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have Y : 0≤1-y := by linarith
  have E1:=E_nonneg l
  have E2:=E_nonneg (r+1)
  have T1 : T m l≤(m:ℝ)*b := by unfold T;change (m:ℝ)*b-E l≤_;linarith
  have T2 : T m (r+1)≤(m:ℝ)*a := by unfold T;change (m:ℝ)*a-E (r+1)≤_;linarith
  have T2' : T m (r+1)≤(m:ℝ) := by linarith [mul_le_mul_of_nonneg_left a1 M.le]
  have N : (bpQ m r l).qn y≤(m:ℝ)*(b*y*(2-y)) := by
    have H:=mul_le_mul_of_nonneg_right T1 hy0
    have J:=mul_le_mul_of_nonneg_right T2' (show 0≤b*y*(1-y) by positivity)
    unfold Quad.qn bpQ
    dsimp only
    change (T m l+b*T m (r+1))*y-b*T m (r+1)*y^2≤_
    nlinarith only [H,J]
  have D : (m:ℝ)*(1+(1+b)*y+(3/2:ℝ)*b*y^2)≤(bpQ m r l).qd y := by
    unfold Quad.qd bpQ
    dsimp only
    change (m:ℝ)*(1+(1+b)*y+(3/2:ℝ)*b*y^2)≤
      (m:ℝ)+2+(((m:ℝ)+1)+b*((m:ℝ)+2)+b*((m:ℝ)+2-(m:ℝ)*a)/2)*y+b*((m:ℝ)+1+(m:ℝ)*a/2)*y^2
    have H:=mul_nonneg (mul_nonneg (mul_nonneg M.le b0) (sub_nonneg.mpr a1)) (mul_nonneg hy0 Y)
    have J:=mul_nonneg b0 hy0
    have K:=mul_nonneg b0 (sq_nonneg y)
    nlinarith only [H,J,K,hy0]
  have P:=limiting_denom_pos b y b0 hy0
  have Q:=Quad.dpos (bpQ m r l) (bpQ_valid m r l hr hl) y hy0
  change (bpQ m r l).val y≤limiting b y
  unfold Quad.val limiting
  apply (div_le_div_iff₀ Q P).2
  have H:=mul_le_mul_of_nonneg_right N P.le
  have Z : 0≤2-y:=by linarith
  have J:=mul_le_mul_of_nonneg_left D (mul_nonneg (mul_nonneg b0 hy0) Z)
  nlinarith only [H,J]

#print axioms breakpoint_limiting_upper
end
end ManySure
