import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
namespace TwoSureSharp
noncomputable section

def c : ℝ := -1/2+3*Real.sqrt 6/5
private theorem sq6 : (Real.sqrt (6:ℝ))^2=6 := Real.sq_sqrt (by norm_num)
private theorem sqrt6lo : (2449489:ℝ)/1000000 ≤ Real.sqrt 6 := by
  have h := sq6
  have hn := Real.sqrt_nonneg (6:ℝ)
  nlinarith [sq_nonneg (Real.sqrt 6-(2449489:ℝ)/1000000)]
private theorem sqrt6hi : Real.sqrt (6:ℝ) ≤ 2449490/1000000 := by
  have h := sq6
  have hn := Real.sqrt_nonneg (6:ℝ)
  nlinarith [sq_nonneg (Real.sqrt 6-(2449490:ℝ)/1000000)]
theorem c_bounds : 0<c ∧ c<1 := by
  unfold c
  constructor <;> linarith [sqrt6lo,sqrt6hi]

def A2 (x y : ℝ) := max 0 (x-(1-x)*2*y/3)
def A1 (x y : ℝ) := max 0 (x-(1-x)*y/2)
def N (x y : ℝ) := 4+4*(x+y)/3+A2 x y+A2 y x+2*(A1 x y+A1 y x)/3
def D (x y : ℝ) := 4+2*(x+y)+A2 x y+A2 y x

def P1 (x y : ℝ) := 6*(x*y+x+y+2)-c*(4*x*y+7*x+7*y+12)
def P2 (x y : ℝ) := 4*x*y+3*x+8*y+12-c*(2*x*y+4*x+9*y+12)
def P3 (x y : ℝ) := 3*x*y+x+9*y+12-c*(2*x*y+4*x+9*y+12)

private theorem quad_nonneg (a b k t : ℝ) (ha : 0<a) (hd : 0≤4*a*k-b^2) : 0≤a*t^2+b*t+k := by
  have hp : 0≤(2*a*t+b)^2+(4*a*k-b^2) := add_nonneg (sq_nonneg _) hd
  have E : (2*a*t+b)^2+(4*a*k-b^2)=4*a*(a*t^2+b*t+k) := by ring
  rw [E] at hp
  exact nonneg_of_mul_nonneg_right hp (by positivity)

private theorem diag_poly (y : ℝ) :
  0≤3*(y^2+2*y+2)-c*((y+2)*(2*y+3)) := by
  let r := Real.sqrt (6:ℝ)
  let a := 4-6*r/5
  let b := 19/2-21*r/5
  let k := 9-18*r/5
  have a0 : 0<a := by dsimp [a,r]; linarith [sqrt6hi]
  have dis : 4*a*k-b^2=5159/100-21*r := by
    dsimp [a,b,k,r]; nlinarith only [sq6]
  have hd : 0≤4*a*k-b^2 := by rw [dis]; dsimp [r]; linarith [sqrt6hi]
  convert quad_nonneg a b k y a0 hd using 1 <;> dsimp [a,b,k,r,c] <;> ring

private theorem upper_poly (y : ℝ) :
  0≤6*(4*y^2+9*y+6)-c*(22*y^2+59*y+36) := by
  let r := Real.sqrt (6:ℝ)
  let a := 35-66*r/5
  let b := 167/2-177*r/5
  let k := 54-108*r/5
  have a0 : 0<a := by dsimp [a,r]; linarith [sqrt6hi]
  have dis : 4*a*k-b^2= -8833/100+183*r/5 := by
    dsimp [a,b,k,r]; nlinarith only [sq6]
  have hd : 0≤4*a*k-b^2 := by rw [dis]; dsimp [r]; linarith [sqrt6lo]
  convert quad_nonneg a b k y a0 hd using 1 <;> dsimp [a,b,k,r,c] <;> ring

private theorem lower_poly (y : ℝ) :
  0≤12*y^2+31*y+24-c*((y+2)*(11*y+12)) := by
  let r := Real.sqrt (6:ℝ)
  let a := 35/2-33*r/5
  let b := 48-102*r/5
  let k := 36-72*r/5
  have a0 : 0<a := by dsimp [a,r]; linarith [sqrt6hi]
  have dis : 4*a*k-b^2=0 := by dsimp [a,b,k,r]; nlinarith only [sq6]
  have hd : 0≤4*a*k-b^2 := by rw [dis]
  convert quad_nonneg a b k y a0 hd using 1 <;> dsimp [a,b,k,r,c] <;> ring

private theorem affine_nonneg (a b lo x hi : ℝ) (hl : lo≤x) (hh : x≤hi)
    (fl : 0≤a*lo+b) (fh : 0≤a*hi+b) : 0≤a*x+b := by
  rcases le_total 0 a with ha|ha
  · nlinarith only [fl,mul_nonneg ha (sub_nonneg.mpr hl)]
  · nlinarith only [fh,mul_nonneg (neg_nonneg.mpr ha) (sub_nonneg.mpr hh)]

private theorem P1_diag (y : ℝ) : 0≤P1 y y := by
  have h := diag_poly y
  unfold P1
  nlinarith only [h]
private theorem P1_upper (y : ℝ) (hy : 0≤y) : 0≤P1 (2*y/(2*y+3)) y := by
  have d : 0<2*y+3 := by linarith
  apply nonneg_of_mul_nonneg_right (a := 2*y+3) _ d
  have E : (2*y+3)*P1 (2*y/(2*y+3)) y = 6*(4*y^2+9*y+6)-c*(22*y^2+59*y+36) := by
    unfold P1; field_simp [d.ne']; ring
  rw [E]; exact upper_poly y
private theorem P2_upper (y : ℝ) (hy : 0≤y) : 0≤P2 (2*y/(2*y+3)) y := by
  have d : 0<2*y+3 := by linarith
  apply nonneg_of_mul_nonneg_right (a := 2*y+3) _ d
  have E : (2*y+3)*P2 (2*y/(2*y+3)) y = 6*(4*y^2+9*y+6)-c*(22*y^2+59*y+36) := by
    unfold P2; field_simp [d.ne']; ring
  rw [E]; exact upper_poly y
private theorem P2_lower (y : ℝ) (hy : 0≤y) : 0≤P2 (y/(y+2)) y := by
  have d : 0<y+2 := by linarith
  apply nonneg_of_mul_nonneg_right (a := y+2) _ d
  have E : (y+2)*P2 (y/(y+2)) y = 12*y^2+31*y+24-c*((y+2)*(11*y+12)) := by
    unfold P2; field_simp [d.ne']; ring
  rw [E]; exact lower_poly y
private theorem P3_lower (y : ℝ) (hy : 0≤y) : 0≤P3 (y/(y+2)) y := by
  have d : 0<y+2 := by linarith
  apply nonneg_of_mul_nonneg_right (a := y+2) _ d
  have E : (y+2)*P3 (y/(y+2)) y = 12*y^2+31*y+24-c*((y+2)*(11*y+12)) := by
    unfold P3; field_simp [d.ne']; ring
  rw [E]; exact lower_poly y
private theorem P3_zero (y : ℝ) (hy : 0≤y) : 0≤P3 0 y := by
  unfold P3
  have h := mul_nonneg (sub_nonneg.mpr c_bounds.2.le) (show 0≤9*y+12 by linarith)
  nlinarith only [h]

private theorem P1_interval (x y : ℝ) (hy : 0≤y) (hx : 2*y/(2*y+3)≤x) (hxy : x≤y) : 0≤P1 x y := by
  let a := 6*y+6-c*(4*y+7)
  let b := 6*y+12-c*(7*y+12)
  have E (t : ℝ) : P1 t y=a*t+b := by dsimp [P1,a,b]; ring
  rw [E]
  apply affine_nonneg a b _ x _ hx hxy
  · rw [←E]; exact P1_upper y hy
  · rw [←E]; exact P1_diag y
private theorem P2_interval (x y : ℝ) (hy : 0≤y) (hl : y/(y+2)≤x) (hh : x≤2*y/(2*y+3)) : 0≤P2 x y := by
  let a := 4*y+3-c*(2*y+4)
  let b := 8*y+12-c*(9*y+12)
  have E (t : ℝ) : P2 t y=a*t+b := by dsimp [P2,a,b]; ring
  rw [E]
  apply affine_nonneg a b _ x _ hl hh
  · rw [←E]; exact P2_lower y hy
  · rw [←E]; exact P2_upper y hy
private theorem P3_interval (x y : ℝ) (hy : 0≤y) (hl : 0≤x) (hh : x≤y/(y+2)) : 0≤P3 x y := by
  let a := 3*y+1-c*(2*y+4)
  let b := 9*y+12-c*(9*y+12)
  have E (t : ℝ) : P3 t y=a*t+b := by dsimp [P3,a,b]; ring
  rw [E]
  apply affine_nonneg a b _ x _ hl hh
  · rw [←E]; exact P3_zero y hy
  · rw [←E]; exact P3_lower y hy

private theorem sorted_bound (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (hx1 : x≤1) (hy1 : y≤1) (hxy : x≤y) : c*D x y≤N x y := by
  have B2 : 0≤y-(1-y)*2*x/3 := by nlinarith only [hxy,hx,mul_nonneg hx hy]
  have B1 : 0≤y-(1-y)*x/2 := by nlinarith only [hxy,hx,mul_nonneg hx hy]
  have eB2 : A2 y x=y-(1-y)*2*x/3 := max_eq_right B2
  have eB1 : A1 y x=y-(1-y)*x/2 := max_eq_right B1
  have D1 : 0<y+2 := by linarith
  have D2 : 0<2*y+3 := by linarith
  have order : y/(y+2)≤2*y/(2*y+3) := by
    apply (div_le_div_iff₀ D1 D2).2; nlinarith only [hy]
  rcases le_total (2*y/(2*y+3)) x with H|H
  · have C2 : 0≤x-(1-x)*2*y/3 := by have q := (div_le_iff₀ D2).1 H; nlinarith only [q]
    have C1 : 0≤x-(1-x)*y/2 := by nlinarith only [C2,mul_nonneg (sub_nonneg.mpr hx1) hy]
    have T := P1_interval x y hy H hxy
    unfold N D;rw [eB2,eB1,show A2 x y=x-(1-x)*2*y/3 from max_eq_right C2,show A1 x y=x-(1-x)*y/2 from max_eq_right C1]
    unfold P1 at T
    nlinarith only [T]
  · have C2 : x-(1-x)*2*y/3≤0 := by have q := (le_div_iff₀ D2).1 H; nlinarith only [q]
    rcases le_total (y/(y+2)) x with J|J
    · have C1 : 0≤x-(1-x)*y/2 := by have q := (div_le_iff₀ D1).1 J; nlinarith only [q]
      have T := P2_interval x y hy J H
      unfold N D;rw [eB2,eB1,show A2 x y=0 from max_eq_left C2,show A1 x y=x-(1-x)*y/2 from max_eq_right C1]
      unfold P2 at T
      nlinarith only [T]
    · have C1 : x-(1-x)*y/2≤0 := by have q := (le_div_iff₀ D1).1 J; nlinarith only [q]
      have T := P3_interval x y hy hx J
      unfold N D;rw [eB2,eB1,show A2 x y=0 from max_eq_left C2,show A1 x y=0 from max_eq_left C1]
      unfold P3 at T
      nlinarith only [T]

theorem two_sure_scalar_bound (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (hx1 : x≤1) (hy1 : y≤1) : c*D x y≤N x y := by
  rcases le_total x y with h|h
  · exact sorted_bound x y hx hy hx1 hy1 h
  · have H := sorted_bound y x hy hx hy1 hx1 h
    unfold N D at *; linarith only [H]
#print axioms two_sure_scalar_bound
end
end TwoSureSharp
