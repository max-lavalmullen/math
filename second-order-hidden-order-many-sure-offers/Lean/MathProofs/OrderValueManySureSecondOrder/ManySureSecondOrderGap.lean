import MathProofs.OrderValueManySureSecondOrder.ManySureSecondOrderConstant
namespace ManySure
open Filter Topology
noncomputable section

def D0 (y : ℝ) := 1+2*y+(3/2:ℝ)*y^2
def A0 (y : ℝ) := y*((2-y)-limiting 1 y*(1+(3/2:ℝ)*y))
def C0 (y : ℝ) := y*(1-y)*(1+limiting 1 y/2)
def remD (b y : ℝ) := 2+(1+3*b)*y+b*y^2
def remG (a b y : ℝ) := limiting 1 y*remD b y-b*y-b*a*y*(1-y)

theorem α_complement (n : ℕ) : 1-α n=1/((n:ℝ)+1) := by
  unfold α
  field_simp [show (n:ℝ)+1≠0 by positivity]
  <;> ring

theorem T_factor (m j : ℕ) : T m j=α j*((m:ℝ)-((j:ℝ)+1)/2+1) := by
  unfold T E α
  field_simp [show (j:ℝ)+1≠0 by positivity]
  <;> ring

theorem bp_qd_exact (m r l : ℕ) (y : ℝ) :
    (bpQ m r l).qd y=(m:ℝ)*(D0 y-(1-α l)*y*(1+(3/2:ℝ)*y)
      +α l*(1-α (r+1))*y*(1-y)/2)+remD (α l) y := by
  unfold bpQ Quad.qd D0 remD
  dsimp only
  ring

theorem bp_qn_exact (m r l : ℕ) (y : ℝ) :
    (bpQ m r l).qn y=
      (m:ℝ)*(y*(2-y)-(1-α l)*y*(2-y)-α l*(1-α (r+1))*y*(1-y))
      -α l*y*((l:ℝ)+1)/2-α l*α (r+1)*y*(1-y)*(((r+1:ℕ):ℝ)+1)/2
      +α l*y+α l*α (r+1)*y*(1-y) := by
  unfold bpQ Quad.qn
  dsimp only
  rw [T_factor m l,T_factor m (r+1)]
  ring

theorem limiting_mul_D0 (y : ℝ) (hy : 0≤y) :
    limiting 1 y*D0 y=y*(2-y) := by
  have P : 0<D0 y := by unfold D0;positivity
  unfold limiting
  change 1*y*(2-y)/(1+(1+1)*y+(3/2:ℝ)*1*y^2)*D0 y=_
  rw [show 1+(1+1)*y+(3/2:ℝ)*1*y^2=D0 y by unfold D0;ring]
  field_simp [P.ne']

theorem gap_numerator (m r l : ℕ) (y : ℝ) (hy : 0≤y) :
    limiting 1 y*(bpQ m r l).qd y-(bpQ m r l).qn y=
      (m:ℝ)*((1-α l)*A0 y+α l*(1-α (r+1))*C0 y)
      +α l*y*((l:ℝ)+1)/2+α l*α (r+1)*y*(1-y)*(((r+1:ℕ):ℝ)+1)/2
      +remG (α (r+1)) (α l) y := by
  rw [bp_qn_exact,bp_qd_exact]
  unfold A0 C0 remG
  have H:=limiting_mul_D0 y hy
  have J:=congrArg (fun z : ℝ => (m:ℝ)*z) H
  push_cast at J ⊢
  ring_nf at J ⊢
  linarith only [J]

def scale (m : ℕ) : ℝ := Real.sqrt (m:ℝ)
def normD (m r l : ℕ) (y : ℝ) := (bpQ m r l).qd y/(m:ℝ)
def Lindex (m j : ℕ) : ℝ := ((j:ℝ)+1)/scale m

theorem scale_pos (m : ℕ) (hm : 0<m) : 0<scale m := by unfold scale;positivity
theorem scale_sq (m : ℕ) : (scale m)^2=(m:ℝ) := Real.sq_sqrt (by positivity)
theorem Lindex_pos (m j : ℕ) (hm : 0<m) : 0<Lindex m j :=
  div_pos (by positivity) (scale_pos m hm)

theorem gap_scaled_exact (m r l : ℕ) (hm : 0<m) (y : ℝ) (hy : 0≤y) :
    scale m*(limiting 1 y*(bpQ m r l).qd y-(bpQ m r l).qn y)/(m:ℝ)=
    A0 y/Lindex m l+α l*y*Lindex m l/2+
    α l*C0 y/Lindex m (r+1)+α l*α (r+1)*y*(1-y)*Lindex m (r+1)/2+
    remG (α (r+1)) (α l) y/scale m := by
  rw [gap_numerator m r l y hy,α_complement l,α_complement (r+1)]
  unfold Lindex
  have s:=scale_pos m hm
  have sq:=scale_sq m
  rw [←sq]
  field_simp [s.ne',show (l:ℝ)+1≠0 by positivity,show ((r+1:ℕ):ℝ)+1≠0 by positivity]
  <;> ring

theorem scaled_value_gap (m r l : ℕ) (hr : r<m) (hl : l≤r+1) (y : ℝ) (hy : 0≤y) :
    scale m*(limiting 1 y-(bpQ m r l).val y)=
    (A0 y/Lindex m l+α l*y*Lindex m l/2+
    α l*C0 y/Lindex m (r+1)+α l*α (r+1)*y*(1-y)*Lindex m (r+1)/2+
    remG (α (r+1)) (α l) y/scale m)/normD m r l y := by
  have hm : 0<m := by omega
  have M : (m:ℝ)≠0 := by positivity
  have D := ((bpQ m r l).dpos (bpQ_valid m r l hr hl) y hy).ne'
  rw [←gap_scaled_exact m r l hm y hy]
  unfold normD Quad.val
  field_simp [M,D]
  <;> ring

theorem amgm_gap (a b t : ℝ) (ha : 0≤a) (hb : 0≤b) (ht : 0<t) :
    2*Real.sqrt (a*b)≤a/t+b*t := by
  have H:=Real.sq_sqrt ha
  have J:=Real.sq_sqrt hb
  have G:=Real.sq_sqrt (mul_nonneg ha hb)
  have S:=Real.sqrt_nonneg (a*b)
  have E : Real.sqrt (a*b)=Real.sqrt a*Real.sqrt b := Real.sqrt_mul ha b
  rw [E]
  have K : 0≤(Real.sqrt a-Real.sqrt b*t)^2 := sq_nonneg _
  have K' : 0≤a+b*t^2-2*Real.sqrt a*Real.sqrt b*t := by
    calc
      _ = (Real.sqrt a-Real.sqrt b*t)^2 := by rw [sub_sq, mul_pow,H,J];ring
      _ ≥ 0 := K
  have ident : (a/t+b*t)*t=a+b*t^2 := by field_simp [ht.ne'];ring
  apply (le_of_mul_le_mul_right ?_ ht)
  rw [ident]
  linarith

def lowerCorrection (a b y : ℝ) :=
  2*Real.sqrt (A0 y*(b*y/2))+2*Real.sqrt (b*C0 y*(b*a*y*(1-y)/2))

theorem correction_lower (m r l : ℕ) (hr : r<m) (hl : l≤r+1) (y : ℝ)
    (hy0 : 0≤y) (hy1 : y≤1) (hA : 0≤A0 y) :
    (lowerCorrection (α (r+1)) (α l) y+
      remG (α (r+1)) (α l) y/scale m)/normD m r l y
    ≤scale m*(limiting 1 y-(bpQ m r l).val y) := by
  rw [scaled_value_gap m r l hr hl y hy0]
  have hm : 0<m := by omega
  have a:=α_nonneg (r+1)
  have b:=α_nonneg l
  have Y : 0≤1-y := by linarith
  have H : 0≤limiting 1 y := by
    unfold limiting
    have Y2 : 0≤2-y := by linarith
    positivity
  have C : 0≤C0 y := by unfold C0;positivity
  apply div_le_div_of_nonneg_right _ (div_nonneg ((bpQ m r l).dpos (bpQ_valid m r l hr hl) y hy0).le (by positivity))
  have J:=amgm_gap (A0 y) (α l*y/2) (Lindex m l) hA (by positivity) (Lindex_pos m l hm)
  have K:=amgm_gap (α l*C0 y) (α l*α (r+1)*y*(1-y)/2) (Lindex m (r+1)) (by positivity) (by positivity) (Lindex_pos m (r+1) hm)
  unfold lowerCorrection
  ring_nf at J K ⊢
  linarith only [J,K]

#print axioms gap_scaled_exact
#print axioms scaled_value_gap
#print axioms correction_lower
end
end ManySure
