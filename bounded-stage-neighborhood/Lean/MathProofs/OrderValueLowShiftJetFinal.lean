import MathProofs.OrderValueLowShiftHiddenJet
import MathProofs.OrderValueLowShiftRevealedJet
import MathProofs.OrderValueLowShiftEpigraph
import Mathlib.Analysis.Convex.Slope
namespace OrderValue
open Filter Set Topology
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false

theorem fourth_low_shift_right_gap
    (g:ℝ→ℝ)(cg:Continuous g)(gz:g 0=1)
    (ga:Antitone g)(gp:∀ t,0≤t→0≤g t)
    (gc:ConvexOn ℝ (univ:Set ℝ) g)
    (U0 U1 U2:ℝ→ℝ)(lam0 lam1 lam2:ℝ)
    (cU0:Continuous U0)(cU1:Continuous U1)(cU2:Continuous U2)
    (aU0:Antitone U0)(aU1:Antitone U1)(aU2:Antitone U2)
    (vU0:ConvexOn ℝ (univ:Set ℝ) U0)(vU1:ConvexOn ℝ (univ:Set ℝ) U1)(vU2:ConvexOn ℝ (univ:Set ℝ) U2)
    (nU0:∀ t,0≤U0 t)(nU1:∀ t,0≤U1 t)(nU2:∀ t,0≤U2 t)
    (lU0:∀ x y:ℝ,x≤y→U0 x-U0 y≤lam0*(y-x))
    (lU1:∀ x y:ℝ,x≤y→U1 x-U1 y≤lam1*(y-x))
    (lU2:∀ x y:ℝ,x≤y→U2 x-U2 y≤lam2*(y-x))
    (da dl dc dq dh kap:ℝ)(p p0:ℝ→ℝ)(hp:RightJet p 0 kap)(pp:∀ᶠ e in 𝓝[>] (0:ℝ),0<p e)
    (cp0:Continuous p0)(tr0:Tendsto (fun t=>p0 t-t) atTop (𝓝 0))
    (p00:0≤p0 0)(p01:p0 0≤p0 1)(p11:1≤p0 1)(p10:p0 1≤p0 0+1)
    (pL pC pH:ℝ→ℝ)(cpL:Continuous pL)(cpC:Continuous pC)(cpH:Continuous pH)
    (tlL:Tendsto pL atBot (𝓝 dl))(trL:Tendsto (fun t=>pL t-t) atTop (𝓝 0))
    (tlC:Tendsto pC atBot (𝓝 dc))(trC:Tendsto (fun t=>pC t-t) atTop (𝓝 0))
    (tlH:Tendsto pH atBot (𝓝 dh))(trH:Tendsto (fun t=>pH t-t) atTop (𝓝 0))
    (pmL:∀ t,dl≤pL t)(ptL:∀ t,t≤pL t)
    (pmC:∀ t,dc≤pC t)(ptC:∀ t,t≤pC t)
    (pmH:∀ t,dh≤pH t)(ptH:∀ t,t≤pH t):
    let s:=Real.sqrt (102:ℝ)
    ∃ d:ℝ,(27-2*s)/321≤d ∧
      Tendsto (fun e=>(h4F (lowShiftMixA s da p p0 U0 lam0 e) (spreadMixB s dq pL pC U1 lam1 e) (spreadMixC pH U2 lam2 e) (jointStageD g e)
        -(267+4*s)/321*r4F (lowShiftMixA s da p p0 U0 lam0 e) (spreadMixB s dq pL pC U1 lam1 e) (spreadMixC pH U2 lam2 e) (jointStageD g e))/e)
        (𝓝[>] (0:ℝ)) (𝓝 d) ∧
      Tendsto (fun e=>r4F (lowShiftMixA s da p p0 U0 lam0 e) (spreadMixB s dq pL pC U1 lam1 e) (spreadMixC pH U2 lam2 e) (jointStageD g e))
        (𝓝[>] (0:ℝ)) (𝓝 (391/77-57/154*s)):=by
  let s:=Real.sqrt (102:ℝ)
  have hr:s^2=102:=Real.sq_sqrt (by norm_num)
  have s0:0≤s:=Real.sqrt_nonneg _
  have sl:(10099504938:ℝ)/10^9≤s:=by
    by_contra! h
    nlinarith only [hr,s0,h,mul_nonneg s0 (show 0≤(10099504938:ℝ)/10^9-s by linarith)]
  have su:s≤(10099504939:ℝ)/10^9:=by
    by_contra! h
    nlinarith only [hr,s0,h,mul_nonneg s0 (show 0≤s-(10099504939:ℝ)/10^9 by linarith)]

  let a0shift:ℝ:=p0 0
  let a1shift:ℝ:=p0 1
  have ha0:a0shift=p0 0:=rfl
  have ha1:a1shift=p0 1:=rfl
  let u0_0:ℝ:=U0 (0:ℝ)
  have hu0_0:u0_0=U0 (0:ℝ):=rfl
  let u0_1:ℝ:=U0 (((-5:ℝ)/7)+((1:ℝ)/7)*s)
  have hu0_1:u0_1=U0 (((-5:ℝ)/7)+((1:ℝ)/7)*s):=rfl
  let u0_2:ℝ:=U0 (1:ℝ)
  have hu0_2:u0_2=U0 (1:ℝ):=rfl
  let u0_3:ℝ:=U0 (((317:ℝ)/77)+((-47:ℝ)/154)*s)
  have hu0_3:u0_3=U0 (((317:ℝ)/77)+((-47:ℝ)/154)*s):=rfl
  let u0_4:ℝ:=U0 (((557:ℝ)/77)+((-47:ℝ)/77)*s)
  have hu0_4:u0_4=U0 (((557:ℝ)/77)+((-47:ℝ)/77)*s):=rfl
  let u1_0:ℝ:=U1 (0:ℝ)
  have hu1_0:u1_0=U1 (0:ℝ):=rfl
  let u1_1:ℝ:=U1 (((24:ℝ)/7)+((-2:ℝ)/7)*s)
  have hu1_1:u1_1=U1 (((24:ℝ)/7)+((-2:ℝ)/7)*s):=rfl
  let u1_2:ℝ:=U1 (1:ℝ)
  have hu1_2:u1_2=U1 (1:ℝ):=rfl
  let u1_3:ℝ:=U1 (((19:ℝ)/7)+((-1:ℝ)/7)*s)
  have hu1_3:u1_3=U1 (((19:ℝ)/7)+((-1:ℝ)/7)*s):=rfl
  let u1_4:ℝ:=U1 (((31:ℝ)/7)+((-2:ℝ)/7)*s)
  have hu1_4:u1_4=U1 (((31:ℝ)/7)+((-2:ℝ)/7)*s):=rfl
  let u2_0:ℝ:=U2 (0:ℝ)
  have hu2_0:u2_0=U2 (0:ℝ):=rfl
  let u2_1:ℝ:=U2 (((24:ℝ)/7)+((-2:ℝ)/7)*s)
  have hu2_1:u2_1=U2 (((24:ℝ)/7)+((-2:ℝ)/7)*s):=rfl
  let u2_2:ℝ:=U2 (((-5:ℝ)/7)+((1:ℝ)/7)*s)
  have hu2_2:u2_2=U2 (((-5:ℝ)/7)+((1:ℝ)/7)*s):=rfl
  let u2_3:ℝ:=U2 (1:ℝ)
  have hu2_3:u2_3=U2 (1:ℝ):=rfl
  let u2_4:ℝ:=U2 (((19:ℝ)/7)+((-1:ℝ)/7)*s)
  have hu2_4:u2_4=U2 (((19:ℝ)/7)+((-1:ℝ)/7)*s):=rfl
  let g3:ℝ:=g (((24:ℝ)/7)+((-2:ℝ)/7)*s)
  have hg3:g3=g (((24:ℝ)/7)+((-2:ℝ)/7)*s):=rfl
  let g1:ℝ:=g (((-5:ℝ)/7)+((1:ℝ)/7)*s)
  have hg1:g1=g (((-5:ℝ)/7)+((1:ℝ)/7)*s):=rfl
  let g0:ℝ:=g (1:ℝ)
  have hg0:g0=g (1:ℝ):=rfl
  let g2:ℝ:=g (((317:ℝ)/77)+((-47:ℝ)/154)*s)
  have hg2:g2=g (((317:ℝ)/77)+((-47:ℝ)/154)*s):=rfl
  let g6:ℝ:=g (((557:ℝ)/77)+((-47:ℝ)/77)*s)
  have hg6:g6=g (((557:ℝ)/77)+((-47:ℝ)/77)*s):=rfl
  let g4:ℝ:=g (((19:ℝ)/7)+((-1:ℝ)/7)*s)
  have hg4:g4=g (((19:ℝ)/7)+((-1:ℝ)/7)*s):=rfl
  let g5:ℝ:=g (((289:ℝ)/77)+((-113:ℝ)/462)*s)
  have hg5:g5=g (((289:ℝ)/77)+((-113:ℝ)/462)*s):=rfl
  let g7:ℝ:=g (((31:ℝ)/7)+((-2:ℝ)/7)*s)
  have hg7:g7=g (((31:ℝ)/7)+((-2:ℝ)/7)*s):=rfl
  let g8:ℝ:=g (((821:ℝ)/77)+((-69:ℝ)/77)*s)
  have hg8:g8=g (((821:ℝ)/77)+((-69:ℝ)/77)*s):=rfl
  let z0:ℝ:=pC (((1:ℝ)/2)*da+dh+((1:ℝ)/6)*g0+((1:ℝ)/3)*g4+((-1:ℝ)/2)*kap+(((-12:ℝ)/7)+((1:ℝ)/7)*s)*lam0+(((5:ℝ)/7)+((-1:ℝ)/7)*s)*lam2+((1:ℝ)/2)*u0_2+((1:ℝ)/2)*u2_0+((1:ℝ)/2)*u2_1)
  have hz0:z0=pC (((1:ℝ)/2)*da+dh+((1:ℝ)/6)*g0+((1:ℝ)/3)*g4+((-1:ℝ)/2)*kap+(((-12:ℝ)/7)+((1:ℝ)/7)*s)*lam0+(((5:ℝ)/7)+((-1:ℝ)/7)*s)*lam2+((1:ℝ)/2)*u0_2+((1:ℝ)/2)*u2_0+((1:ℝ)/2)*u2_1):=rfl
  let z1:ℝ:=pL (((1:ℝ)/2)*a0shift+((1:ℝ)/2)*a1shift+da+((1:ℝ)/2)*g3+(((-24:ℝ)/7)+((2:ℝ)/7)*s)*lam0+u0_0)
  have hz1:z1=pL (((1:ℝ)/2)*a0shift+((1:ℝ)/2)*a1shift+da+((1:ℝ)/2)*g3+(((-24:ℝ)/7)+((2:ℝ)/7)*s)*lam0+u0_0):=rfl
  let z2:ℝ:=pL (a0shift+da+(((-24:ℝ)/7)+((2:ℝ)/7)*s)*lam0+u0_0)
  have hz2:z2=pL (a0shift+da+(((-24:ℝ)/7)+((2:ℝ)/7)*s)*lam0+u0_0):=rfl
  let z3:ℝ:=pH (((1:ℝ)/2)*da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+((1:ℝ)/3)*g0+((1:ℝ)/6)*g1+(((5:ℝ)/14)+((-1:ℝ)/14)*s)*kap+(((-12:ℝ)/7)+((1:ℝ)/7)*s)*lam0+(((17:ℝ)/7)+((-2:ℝ)/7)*s)*lam1+((1:ℝ)/2)*u0_1+((1:ℝ)/2)*u1_0+((1:ℝ)/2)*u1_1+(((-4:ℝ)/11)+((2:ℝ)/33)*s)*z1+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*z2)
  have hz3:z3=pH (((1:ℝ)/2)*da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+((1:ℝ)/3)*g0+((1:ℝ)/6)*g1+(((5:ℝ)/14)+((-1:ℝ)/14)*s)*kap+(((-12:ℝ)/7)+((1:ℝ)/7)*s)*lam0+(((17:ℝ)/7)+((-2:ℝ)/7)*s)*lam1+((1:ℝ)/2)*u0_1+((1:ℝ)/2)*u1_0+((1:ℝ)/2)*u1_1+(((-4:ℝ)/11)+((2:ℝ)/33)*s)*z1+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*z2):=rfl
  let z4:ℝ:=pC (((1:ℝ)/2)*da+dh+((-1:ℝ)/2)*kap+(((-12:ℝ)/7)+((1:ℝ)/7)*s)*lam0+(((5:ℝ)/7)+((-1:ℝ)/7)*s)*lam2+((1:ℝ)/2)*u0_2+((1:ℝ)/2)*u2_0+((1:ℝ)/2)*u2_1)
  have hz4:z4=pC (((1:ℝ)/2)*da+dh+((-1:ℝ)/2)*kap+(((-12:ℝ)/7)+((1:ℝ)/7)*s)*lam0+(((5:ℝ)/7)+((-1:ℝ)/7)*s)*lam2+((1:ℝ)/2)*u0_2+((1:ℝ)/2)*u2_0+((1:ℝ)/2)*u2_1):=rfl
  let z5:ℝ:=pH (((1:ℝ)/2)*da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+(((5:ℝ)/14)+((-1:ℝ)/14)*s)*kap+(((-12:ℝ)/7)+((1:ℝ)/7)*s)*lam0+(((17:ℝ)/7)+((-2:ℝ)/7)*s)*lam1+((1:ℝ)/2)*u0_1+((1:ℝ)/2)*u1_0+((1:ℝ)/2)*u1_1+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*z2)
  have hz5:z5=pH (((1:ℝ)/2)*da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+(((5:ℝ)/14)+((-1:ℝ)/14)*s)*kap+(((-12:ℝ)/7)+((1:ℝ)/7)*s)*lam0+(((17:ℝ)/7)+((-2:ℝ)/7)*s)*lam1+((1:ℝ)/2)*u0_1+((1:ℝ)/2)*u1_0+((1:ℝ)/2)*u1_1+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*z2):=rfl
  let z6:ℝ:=pL (a1shift+da+(((-24:ℝ)/7)+((2:ℝ)/7)*s)*lam0+u0_0)
  have hz6:z6=pL (a1shift+da+(((-24:ℝ)/7)+((2:ℝ)/7)*s)*lam0+u0_0):=rfl
  let z7:ℝ:=pL (a0shift+da+g3+(((-24:ℝ)/7)+((2:ℝ)/7)*s)*lam0+u0_0)
  have hz7:z7=pL (a0shift+da+g3+(((-24:ℝ)/7)+((2:ℝ)/7)*s)*lam0+u0_0):=rfl
  have C2:0≤((-g0)+g1):=by
    have K:=ga (show (((-5:ℝ)/7)+((1:ℝ)/7)*s)≤(1:ℝ) by linarith only [sl,su])
    change g0≤g1 at K
    linarith only [K]
  have C7:0≤(g5+(-g7)):=by
    have K:=ga (show (((289:ℝ)/77)+((-113:ℝ)/462)*s)≤(((31:ℝ)/7)+((-2:ℝ)/7)*s) by linarith only [sl,su])
    change g7≤g5 at K
    linarith only [K]
  have C8:0≤(g7+(-g8)):=by
    have K:=ga (show (((31:ℝ)/7)+((-2:ℝ)/7)*s)≤(((821:ℝ)/77)+((-69:ℝ)/77)*s) by linarith only [sl,su])
    change g8≤g7 at K
    linarith only [K]
  have C9:0≤(g8):=by
    exact gp _ (by linarith only [sl,su])
  have C11:0≤(((2:ℝ)+((1:ℝ)/6)*s)*g0+(((-51:ℝ)/11)+((-29:ℝ)/66)*s)*g1+(((29:ℝ)/11)+((3:ℝ)/11)*s)*g3):=by
    have h01:(((24:ℝ)/7)+((-2:ℝ)/7)*s)<(((-5:ℝ)/7)+((1:ℝ)/7)*s):=by linarith only [sl,su]
    have h12:(((-5:ℝ)/7)+((1:ℝ)/7)*s)<(1:ℝ):=by linarith only [sl,su]
    have K:=gc.slope_mono_adjacent (mem_univ (((24:ℝ)/7)+((-2:ℝ)/7)*s)) (mem_univ (1:ℝ)) h01 h12
    change (g1-g3)/((((-5:ℝ)/7)+((1:ℝ)/7)*s)-(((24:ℝ)/7)+((-2:ℝ)/7)*s))≤(g0-g1)/((1:ℝ)-(((-5:ℝ)/7)+((1:ℝ)/7)*s)) at K
    have i1:((((-5:ℝ)/7)+((1:ℝ)/7)*s)-(((24:ℝ)/7)+((-2:ℝ)/7)*s))⁻¹=(((29:ℝ)/11)+((3:ℝ)/11)*s):=by
      apply inv_eq_of_mul_eq_one_left
      ring_nf <;> try rw [hr] <;> ring
    have i2:((1:ℝ)-(((-5:ℝ)/7)+((1:ℝ)/7)*s))⁻¹=((2:ℝ)+((1:ℝ)/6)*s):=by
      apply inv_eq_of_mul_eq_one_left
      ring_nf <;> try rw [hr] <;> ring
    simp only [div_eq_mul_inv] at K i1 i2
    rw [i1,i2] at K
    linarith only [K]
  have C12:0≤((((-182:ℝ)/11)+((-35:ℝ)/22)*s)*g0+((2:ℝ)+((1:ℝ)/6)*s)*g1+(((160:ℝ)/11)+((47:ℝ)/33)*s)*g2):=by
    have h01:(((-5:ℝ)/7)+((1:ℝ)/7)*s)<(1:ℝ):=by linarith only [sl,su]
    have h12:(1:ℝ)<(((317:ℝ)/77)+((-47:ℝ)/154)*s):=by linarith only [sl,su]
    have K:=gc.slope_mono_adjacent (mem_univ (((-5:ℝ)/7)+((1:ℝ)/7)*s)) (mem_univ (((317:ℝ)/77)+((-47:ℝ)/154)*s)) h01 h12
    change (g0-g1)/((1:ℝ)-(((-5:ℝ)/7)+((1:ℝ)/7)*s))≤(g2-g0)/((((317:ℝ)/77)+((-47:ℝ)/154)*s)-(1:ℝ)) at K
    have i1:((1:ℝ)-(((-5:ℝ)/7)+((1:ℝ)/7)*s))⁻¹=((2:ℝ)+((1:ℝ)/6)*s):=by
      apply inv_eq_of_mul_eq_one_left
      ring_nf <;> try rw [hr] <;> ring
    have i2:((((317:ℝ)/77)+((-47:ℝ)/154)*s)-(1:ℝ))⁻¹=(((160:ℝ)/11)+((47:ℝ)/33)*s):=by
      apply inv_eq_of_mul_eq_one_left
      ring_nf <;> try rw [hr] <;> ring
    simp only [div_eq_mul_inv] at K i1 i2
    rw [i1,i2] at K
    linarith only [K]
  have C13:0≤((((160:ℝ)/11)+((47:ℝ)/33)*s)*g0+(((-320:ℝ)/11)+((-94:ℝ)/33)*s)*g2+(((160:ℝ)/11)+((47:ℝ)/33)*s)*g6):=by
    have h01:(1:ℝ)<(((317:ℝ)/77)+((-47:ℝ)/154)*s):=by linarith only [sl,su]
    have h12:(((317:ℝ)/77)+((-47:ℝ)/154)*s)<(((557:ℝ)/77)+((-47:ℝ)/77)*s):=by linarith only [sl,su]
    have K:=gc.slope_mono_adjacent (mem_univ (1:ℝ)) (mem_univ (((557:ℝ)/77)+((-47:ℝ)/77)*s)) h01 h12
    change (g2-g0)/((((317:ℝ)/77)+((-47:ℝ)/154)*s)-(1:ℝ))≤(g6-g2)/((((557:ℝ)/77)+((-47:ℝ)/77)*s)-(((317:ℝ)/77)+((-47:ℝ)/154)*s)) at K
    have i1:((((317:ℝ)/77)+((-47:ℝ)/154)*s)-(1:ℝ))⁻¹=(((160:ℝ)/11)+((47:ℝ)/33)*s):=by
      apply inv_eq_of_mul_eq_one_left
      ring_nf <;> try rw [hr] <;> ring
    have i2:((((557:ℝ)/77)+((-47:ℝ)/77)*s)-(((317:ℝ)/77)+((-47:ℝ)/154)*s))⁻¹=(((160:ℝ)/11)+((47:ℝ)/33)*s):=by
      apply inv_eq_of_mul_eq_one_left
      ring_nf <;> try rw [hr] <;> ring
    simp only [div_eq_mul_inv] at K i1 i2
    rw [i1,i2] at K
    linarith only [K]
  have C14:0≤((((160:ℝ)/11)+((47:ℝ)/33)*s)*g2+(((29:ℝ)/12)+((1:ℝ)/4)*s)*g4+(((-2239:ℝ)/132)+((-221:ℝ)/132)*s)*g6):=by
    have h01:(((317:ℝ)/77)+((-47:ℝ)/154)*s)<(((557:ℝ)/77)+((-47:ℝ)/77)*s):=by linarith only [sl,su]
    have h12:(((557:ℝ)/77)+((-47:ℝ)/77)*s)<(((19:ℝ)/7)+((-1:ℝ)/7)*s):=by linarith only [sl,su]
    have K:=gc.slope_mono_adjacent (mem_univ (((317:ℝ)/77)+((-47:ℝ)/154)*s)) (mem_univ (((19:ℝ)/7)+((-1:ℝ)/7)*s)) h01 h12
    change (g6-g2)/((((557:ℝ)/77)+((-47:ℝ)/77)*s)-(((317:ℝ)/77)+((-47:ℝ)/154)*s))≤(g4-g6)/((((19:ℝ)/7)+((-1:ℝ)/7)*s)-(((557:ℝ)/77)+((-47:ℝ)/77)*s)) at K
    have i1:((((557:ℝ)/77)+((-47:ℝ)/77)*s)-(((317:ℝ)/77)+((-47:ℝ)/154)*s))⁻¹=(((160:ℝ)/11)+((47:ℝ)/33)*s):=by
      apply inv_eq_of_mul_eq_one_left
      ring_nf <;> try rw [hr] <;> ring
    have i2:((((19:ℝ)/7)+((-1:ℝ)/7)*s)-(((557:ℝ)/77)+((-47:ℝ)/77)*s))⁻¹=(((29:ℝ)/12)+((1:ℝ)/4)*s):=by
      apply inv_eq_of_mul_eq_one_left
      ring_nf <;> try rw [hr] <;> ring
    simp only [div_eq_mul_inv] at K i1 i2
    rw [i1,i2] at K
    linarith only [K]
  have C15:0≤((((-6079:ℝ)/132)+((-199:ℝ)/44)*s)*g4+(((480:ℝ)/11)+((47:ℝ)/11)*s)*g5+(((29:ℝ)/12)+((1:ℝ)/4)*s)*g6):=by
    have h01:(((557:ℝ)/77)+((-47:ℝ)/77)*s)<(((19:ℝ)/7)+((-1:ℝ)/7)*s):=by linarith only [sl,su]
    have h12:(((19:ℝ)/7)+((-1:ℝ)/7)*s)<(((289:ℝ)/77)+((-113:ℝ)/462)*s):=by linarith only [sl,su]
    have K:=gc.slope_mono_adjacent (mem_univ (((557:ℝ)/77)+((-47:ℝ)/77)*s)) (mem_univ (((289:ℝ)/77)+((-113:ℝ)/462)*s)) h01 h12
    change (g4-g6)/((((19:ℝ)/7)+((-1:ℝ)/7)*s)-(((557:ℝ)/77)+((-47:ℝ)/77)*s))≤(g5-g4)/((((289:ℝ)/77)+((-113:ℝ)/462)*s)-(((19:ℝ)/7)+((-1:ℝ)/7)*s)) at K
    have i1:((((19:ℝ)/7)+((-1:ℝ)/7)*s)-(((557:ℝ)/77)+((-47:ℝ)/77)*s))⁻¹=(((29:ℝ)/12)+((1:ℝ)/4)*s):=by
      apply inv_eq_of_mul_eq_one_left
      ring_nf <;> try rw [hr] <;> ring
    have i2:((((289:ℝ)/77)+((-113:ℝ)/462)*s)-(((19:ℝ)/7)+((-1:ℝ)/7)*s))⁻¹=(((480:ℝ)/11)+((47:ℝ)/11)*s):=by
      apply inv_eq_of_mul_eq_one_left
      ring_nf <;> try rw [hr] <;> ring
    simp only [div_eq_mul_inv] at K i1 i2
    rw [i1,i2] at K
    linarith only [K]
  have C20:0≤(u0_0+(-u0_1)):=by
    have K:=aU0 (show (0:ℝ)≤(((-5:ℝ)/7)+((1:ℝ)/7)*s) by linarith only [sl,su])
    change u0_1≤u0_0 at K
    linarith only [K]
  have C23:0≤(u0_3+(-u0_4)):=by
    have K:=aU0 (show (((317:ℝ)/77)+((-47:ℝ)/154)*s)≤(((557:ℝ)/77)+((-47:ℝ)/77)*s) by linarith only [sl,su])
    change u0_4≤u0_3 at K
    linarith only [K]
  have C28:0≤((((5:ℝ)/11)+((1:ℝ)/11)*s)*u0_0+(((-27:ℝ)/11)+((-17:ℝ)/66)*s)*u0_1+((2:ℝ)+((1:ℝ)/6)*s)*u0_2):=by
    have h01:(0:ℝ)<(((-5:ℝ)/7)+((1:ℝ)/7)*s):=by linarith only [sl,su]
    have h12:(((-5:ℝ)/7)+((1:ℝ)/7)*s)<(1:ℝ):=by linarith only [sl,su]
    have K:=vU0.slope_mono_adjacent (mem_univ (0:ℝ)) (mem_univ (1:ℝ)) h01 h12
    change (u0_1-u0_0)/((((-5:ℝ)/7)+((1:ℝ)/7)*s)-(0:ℝ))≤(u0_2-u0_1)/((1:ℝ)-(((-5:ℝ)/7)+((1:ℝ)/7)*s)) at K
    have i1:((((-5:ℝ)/7)+((1:ℝ)/7)*s)-(0:ℝ))⁻¹=(((5:ℝ)/11)+((1:ℝ)/11)*s):=by
      apply inv_eq_of_mul_eq_one_left
      ring_nf <;> try rw [hr] <;> ring
    have i2:((1:ℝ)-(((-5:ℝ)/7)+((1:ℝ)/7)*s))⁻¹=((2:ℝ)+((1:ℝ)/6)*s):=by
      apply inv_eq_of_mul_eq_one_left
      ring_nf <;> try rw [hr] <;> ring
    simp only [div_eq_mul_inv] at K i1 i2
    rw [i1,i2] at K
    linarith only [K]
  have C29:0≤(((2:ℝ)+((1:ℝ)/6)*s)*u0_1+(((-182:ℝ)/11)+((-35:ℝ)/22)*s)*u0_2+(((160:ℝ)/11)+((47:ℝ)/33)*s)*u0_3):=by
    have h01:(((-5:ℝ)/7)+((1:ℝ)/7)*s)<(1:ℝ):=by linarith only [sl,su]
    have h12:(1:ℝ)<(((317:ℝ)/77)+((-47:ℝ)/154)*s):=by linarith only [sl,su]
    have K:=vU0.slope_mono_adjacent (mem_univ (((-5:ℝ)/7)+((1:ℝ)/7)*s)) (mem_univ (((317:ℝ)/77)+((-47:ℝ)/154)*s)) h01 h12
    change (u0_2-u0_1)/((1:ℝ)-(((-5:ℝ)/7)+((1:ℝ)/7)*s))≤(u0_3-u0_2)/((((317:ℝ)/77)+((-47:ℝ)/154)*s)-(1:ℝ)) at K
    have i1:((1:ℝ)-(((-5:ℝ)/7)+((1:ℝ)/7)*s))⁻¹=((2:ℝ)+((1:ℝ)/6)*s):=by
      apply inv_eq_of_mul_eq_one_left
      ring_nf <;> try rw [hr] <;> ring
    have i2:((((317:ℝ)/77)+((-47:ℝ)/154)*s)-(1:ℝ))⁻¹=(((160:ℝ)/11)+((47:ℝ)/33)*s):=by
      apply inv_eq_of_mul_eq_one_left
      ring_nf <;> try rw [hr] <;> ring
    simp only [div_eq_mul_inv] at K i1 i2
    rw [i1,i2] at K
    linarith only [K]
  have C32:0≤(u1_4):=by
    exact nU1 _
  have C36:0≤(u1_3+(-u1_4)):=by
    have K:=aU1 (show (((19:ℝ)/7)+((-1:ℝ)/7)*s)≤(((31:ℝ)/7)+((-2:ℝ)/7)*s) by linarith only [sl,su])
    change u1_4≤u1_3 at K
    linarith only [K]
  have C37:0≤((((24:ℝ)/7)+((-2:ℝ)/7)*s)*lam1+(-u1_0)+u1_1):=by
    have K:=lU1 ((0:ℝ)) ((((24:ℝ)/7)+((-2:ℝ)/7)*s)) (by linarith only [sl,su])
    change u1_0-u1_1≤lam1*((((24:ℝ)/7)+((-2:ℝ)/7)*s)-(0:ℝ)) at K
    ring_nf at K ⊢
    linarith only [K]
  have C42:0≤(((1:ℝ)+((2:ℝ)/17)*s)*u1_1+((-3:ℝ)+((-29:ℝ)/102)*s)*u1_2+((2:ℝ)+((1:ℝ)/6)*s)*u1_3):=by
    have h01:(((24:ℝ)/7)+((-2:ℝ)/7)*s)<(1:ℝ):=by linarith only [sl,su]
    have h12:(1:ℝ)<(((19:ℝ)/7)+((-1:ℝ)/7)*s):=by linarith only [sl,su]
    have K:=vU1.slope_mono_adjacent (mem_univ (((24:ℝ)/7)+((-2:ℝ)/7)*s)) (mem_univ (((19:ℝ)/7)+((-1:ℝ)/7)*s)) h01 h12
    change (u1_2-u1_1)/((1:ℝ)-(((24:ℝ)/7)+((-2:ℝ)/7)*s))≤(u1_3-u1_2)/((((19:ℝ)/7)+((-1:ℝ)/7)*s)-(1:ℝ)) at K
    have i1:((1:ℝ)-(((24:ℝ)/7)+((-2:ℝ)/7)*s))⁻¹=((1:ℝ)+((2:ℝ)/17)*s):=by
      apply inv_eq_of_mul_eq_one_left
      ring_nf <;> try rw [hr] <;> ring
    have i2:((((19:ℝ)/7)+((-1:ℝ)/7)*s)-(1:ℝ))⁻¹=((2:ℝ)+((1:ℝ)/6)*s):=by
      apply inv_eq_of_mul_eq_one_left
      ring_nf <;> try rw [hr] <;> ring
    simp only [div_eq_mul_inv] at K i1 i2
    rw [i1,i2] at K
    linarith only [K]
  have C45:0≤(u2_4):=by
    exact nU2 _
  have C49:0≤(u2_3+(-u2_4)):=by
    have K:=aU2 (show (1:ℝ)≤(((19:ℝ)/7)+((-1:ℝ)/7)*s) by linarith only [sl,su])
    change u2_4≤u2_3 at K
    linarith only [K]
  have C52:0≤((((12:ℝ)/7)+((-1:ℝ)/7)*s)*lam2+(-u2_2)+u2_3):=by
    have K:=lU2 ((((-5:ℝ)/7)+((1:ℝ)/7)*s)) ((1:ℝ)) (by linarith only [sl,su])
    change u2_2-u2_3≤lam2*((1:ℝ)-(((-5:ℝ)/7)+((1:ℝ)/7)*s)) at K
    ring_nf at K ⊢
    linarith only [K]
  have C54:0≤(((1:ℝ)+((1:ℝ)/12)*s)*u2_0+(((-40:ℝ)/11)+((-47:ℝ)/132)*s)*u2_1+(((29:ℝ)/11)+((3:ℝ)/11)*s)*u2_2):=by
    have h01:(0:ℝ)<(((24:ℝ)/7)+((-2:ℝ)/7)*s):=by linarith only [sl,su]
    have h12:(((24:ℝ)/7)+((-2:ℝ)/7)*s)<(((-5:ℝ)/7)+((1:ℝ)/7)*s):=by linarith only [sl,su]
    have K:=vU2.slope_mono_adjacent (mem_univ (0:ℝ)) (mem_univ (((-5:ℝ)/7)+((1:ℝ)/7)*s)) h01 h12
    change (u2_1-u2_0)/((((24:ℝ)/7)+((-2:ℝ)/7)*s)-(0:ℝ))≤(u2_2-u2_1)/((((-5:ℝ)/7)+((1:ℝ)/7)*s)-(((24:ℝ)/7)+((-2:ℝ)/7)*s)) at K
    have i1:((((24:ℝ)/7)+((-2:ℝ)/7)*s)-(0:ℝ))⁻¹=((1:ℝ)+((1:ℝ)/12)*s):=by
      apply inv_eq_of_mul_eq_one_left
      ring_nf <;> try rw [hr] <;> ring
    have i2:((((-5:ℝ)/7)+((1:ℝ)/7)*s)-(((24:ℝ)/7)+((-2:ℝ)/7)*s))⁻¹=(((29:ℝ)/11)+((3:ℝ)/11)*s):=by
      apply inv_eq_of_mul_eq_one_left
      ring_nf <;> try rw [hr] <;> ring
    simp only [div_eq_mul_inv] at K i1 i2
    rw [i1,i2] at K
    linarith only [K]
  have C55:0≤((((29:ℝ)/11)+((3:ℝ)/11)*s)*u2_1+(((-51:ℝ)/11)+((-29:ℝ)/66)*s)*u2_2+((2:ℝ)+((1:ℝ)/6)*s)*u2_3):=by
    have h01:(((24:ℝ)/7)+((-2:ℝ)/7)*s)<(((-5:ℝ)/7)+((1:ℝ)/7)*s):=by linarith only [sl,su]
    have h12:(((-5:ℝ)/7)+((1:ℝ)/7)*s)<(1:ℝ):=by linarith only [sl,su]
    have K:=vU2.slope_mono_adjacent (mem_univ (((24:ℝ)/7)+((-2:ℝ)/7)*s)) (mem_univ (1:ℝ)) h01 h12
    change (u2_2-u2_1)/((((-5:ℝ)/7)+((1:ℝ)/7)*s)-(((24:ℝ)/7)+((-2:ℝ)/7)*s))≤(u2_3-u2_2)/((1:ℝ)-(((-5:ℝ)/7)+((1:ℝ)/7)*s)) at K
    have i1:((((-5:ℝ)/7)+((1:ℝ)/7)*s)-(((24:ℝ)/7)+((-2:ℝ)/7)*s))⁻¹=(((29:ℝ)/11)+((3:ℝ)/11)*s):=by
      apply inv_eq_of_mul_eq_one_left
      ring_nf <;> try rw [hr] <;> ring
    have i2:((1:ℝ)-(((-5:ℝ)/7)+((1:ℝ)/7)*s))⁻¹=((2:ℝ)+((1:ℝ)/6)*s):=by
      apply inv_eq_of_mul_eq_one_left
      ring_nf <;> try rw [hr] <;> ring
    simp only [div_eq_mul_inv] at K i1 i2
    rw [i1,i2] at K
    linarith only [K]
  have C57:0≤((-dc)+z0):=by
    have K:(dc)≤z0:=by rw [hz0]; exact pmC _
    linarith only [K]
  have C58:0≤(((-1:ℝ)/2)*da+(-dh)+((-1:ℝ)/6)*g0+((-1:ℝ)/3)*g4+((1:ℝ)/2)*kap+(((12:ℝ)/7)+((-1:ℝ)/7)*s)*lam0+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*lam2+((-1:ℝ)/2)*u0_2+((-1:ℝ)/2)*u2_0+((-1:ℝ)/2)*u2_1+z0):=by
    have K:(((1:ℝ)/2)*da+dh+((1:ℝ)/6)*g0+((1:ℝ)/3)*g4+((-1:ℝ)/2)*kap+(((-12:ℝ)/7)+((1:ℝ)/7)*s)*lam0+(((5:ℝ)/7)+((-1:ℝ)/7)*s)*lam2+((1:ℝ)/2)*u0_2+((1:ℝ)/2)*u2_0+((1:ℝ)/2)*u2_1)≤z0:=by rw [hz0]; exact ptC _
    linarith only [K]
  have C59:0≤((-dl)+z1):=by
    have K:(dl)≤z1:=by rw [hz1]; exact pmL _
    linarith only [K]
  have C60:0≤(((-1:ℝ)/2)*a0shift+((-1:ℝ)/2)*a1shift+(-da)+((-1:ℝ)/2)*g3+(((24:ℝ)/7)+((-2:ℝ)/7)*s)*lam0+(-u0_0)+z1):=by
    have K:(((1:ℝ)/2)*a0shift+((1:ℝ)/2)*a1shift+da+((1:ℝ)/2)*g3+(((-24:ℝ)/7)+((2:ℝ)/7)*s)*lam0+u0_0)≤z1:=by rw [hz1]; exact ptL _
    linarith only [K]
  have C61:0≤((-dl)+z2):=by
    have K:(dl)≤z2:=by rw [hz2]; exact pmL _
    linarith only [K]
  have C63:0≤((-dh)+z3):=by
    have K:(dh)≤z3:=by rw [hz3]; exact pmH _
    linarith only [K]
  have C64:0≤(((-1:ℝ)/2)*da+(((-23:ℝ)/11)+((2:ℝ)/11)*s)*dc+(((6:ℝ)/11)+((-1:ℝ)/11)*s)*dl+(((5:ℝ)/7)+((-1:ℝ)/7)*s)*dq+((-1:ℝ)/3)*g0+((-1:ℝ)/6)*g1+(((-5:ℝ)/14)+((1:ℝ)/14)*s)*kap+(((12:ℝ)/7)+((-1:ℝ)/7)*s)*lam0+(((-17:ℝ)/7)+((2:ℝ)/7)*s)*lam1+((-1:ℝ)/2)*u0_1+((-1:ℝ)/2)*u1_0+((-1:ℝ)/2)*u1_1+(((4:ℝ)/11)+((-2:ℝ)/33)*s)*z1+(((2:ℝ)/11)+((-1:ℝ)/33)*s)*z2+z3):=by
    have K:(((1:ℝ)/2)*da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+((1:ℝ)/3)*g0+((1:ℝ)/6)*g1+(((5:ℝ)/14)+((-1:ℝ)/14)*s)*kap+(((-12:ℝ)/7)+((1:ℝ)/7)*s)*lam0+(((17:ℝ)/7)+((-2:ℝ)/7)*s)*lam1+((1:ℝ)/2)*u0_1+((1:ℝ)/2)*u1_0+((1:ℝ)/2)*u1_1+(((-4:ℝ)/11)+((2:ℝ)/33)*s)*z1+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*z2)≤z3:=by rw [hz3]; exact ptH _
    linarith only [K]
  have C65:0≤((-dc)+z4):=by
    have K:(dc)≤z4:=by rw [hz4]; exact pmC _
    linarith only [K]
  have C67:0≤((-dh)+z5):=by
    have K:(dh)≤z5:=by rw [hz5]; exact pmH _
    linarith only [K]
  have C73:0≤(kap):=by
    exact (rareRate_eventual_probability hp pp).2
  have C74:0≤(a0shift):=by
    exact p00
  have C76:0≤(a1shift+(-1:ℝ)):=by
    have K:1≤a1shift:=p11
    linarith only [K]
  have LB:=fourth_low_shift_epigraph s hr sl su da dl dc dq dh kap a0shift a1shift u0_0 u0_1 u0_2 u0_3 u0_4 lam0 u1_0 u1_1 u1_2 u1_3 u1_4 lam1 u2_0 u2_1 u2_2 u2_3 u2_4 lam2 g3 g1 g0 g2 g6 g4 g5 g7 g8 z0 z1 z2 z3 z4 z5 z6 z7 (by simpa only [one_mul,neg_one_mul] using C2) (by simpa only [one_mul,neg_one_mul] using C7) (by simpa only [one_mul,neg_one_mul] using C8) (by simpa only [one_mul,neg_one_mul] using C9) (by simpa only [one_mul,neg_one_mul] using C11) (by simpa only [one_mul,neg_one_mul] using C12) (by simpa only [one_mul,neg_one_mul] using C13) (by simpa only [one_mul,neg_one_mul] using C14) (by simpa only [one_mul,neg_one_mul] using C15) (by simpa only [one_mul,neg_one_mul] using C20) (by simpa only [one_mul,neg_one_mul] using C23) (by simpa only [one_mul,neg_one_mul] using C28) (by simpa only [one_mul,neg_one_mul] using C29) (by simpa only [one_mul,neg_one_mul] using C32) (by simpa only [one_mul,neg_one_mul] using C36) (by simpa only [one_mul,neg_one_mul] using C37) (by simpa only [one_mul,neg_one_mul] using C42) (by simpa only [one_mul,neg_one_mul] using C45) (by simpa only [one_mul,neg_one_mul] using C49) (by simpa only [one_mul,neg_one_mul] using C52) (by simpa only [one_mul,neg_one_mul] using C54) (by simpa only [one_mul,neg_one_mul] using C55) (by simpa only [one_mul,neg_one_mul] using C57) (by simpa only [one_mul,neg_one_mul] using C58) (by simpa only [one_mul,neg_one_mul] using C59) (by simpa only [one_mul,neg_one_mul] using C60) (by simpa only [one_mul,neg_one_mul] using C61) (by simpa only [one_mul,neg_one_mul] using C63) (by simpa only [one_mul,neg_one_mul] using C64) (by simpa only [one_mul,neg_one_mul] using C65) (by simpa only [one_mul,neg_one_mul] using C67) (by simpa only [one_mul,neg_one_mul] using C73) (by simpa only [one_mul,neg_one_mul] using C74) (by simpa only [one_mul,neg_one_mul] using C76)
  have B:((27:ℝ)-2*s)/321≤((((-1423:ℝ)/3531)+((233:ℝ)/10593)*s)*da+(((-1432:ℝ)/3531)+((38:ℝ)/1177)*s)*dc+(((-670:ℝ)/1177)+((137:ℝ)/3531)*s)*dh+(((398:ℝ)/3531)+((-27:ℝ)/1177)*s)*dl+(((-271:ℝ)/4494)+((-65:ℝ)/6741)*s)*dq+(((-3913:ℝ)/28248)+((5:ℝ)/2354)*s)*g0+(((-89:ℝ)/2568)+((-1:ℝ)/1926)*s)*g1+((1:ℝ)/12)*g2+(((-2263:ℝ)/14124)+((299:ℝ)/21186)*s)*g4+((1:ℝ)/4)*g5+(((-89:ℝ)/1284)+((-1:ℝ)/963)*s)*g6+(((-89:ℝ)/856)+((-1:ℝ)/642)*s)*g7+(((-89:ℝ)/2568)+((-1:ℝ)/1926)*s)*g8+(((-383:ℝ)/3531)+((515:ℝ)/21186)*s)*kap+(((49996:ℝ)/24717)+((-1570:ℝ)/8239)*s)*lam0+(((1627:ℝ)/4494)+((-157:ℝ)/6741)*s)*lam1+(((6733:ℝ)/49434)+((-985:ℝ)/148302)*s)*lam2+(((-89:ℝ)/642)+((-2:ℝ)/963)*s)*u0_1+(((-1621:ℝ)/3531)+((277:ℝ)/10593)*s)*u0_2+((1:ℝ)/3)*u0_3+(((-89:ℝ)/642)+((-2:ℝ)/963)*s)*u0_4+(((-89:ℝ)/642)+((-2:ℝ)/963)*s)*u1_0+(((-71:ℝ)/642)+((-4:ℝ)/963)*s)*u1_2+((1:ℝ)/3)*u1_3+(((-89:ℝ)/642)+((-2:ℝ)/963)*s)*u1_4+(((-917:ℝ)/2354)+((377:ℝ)/10593)*s)*u2_0+(((-244:ℝ)/3531)+((26:ℝ)/3531)*s)*u2_1+(((-71:ℝ)/642)+((-4:ℝ)/963)*s)*u2_2+((1:ℝ)/3)*u2_3+(((-89:ℝ)/642)+((-2:ℝ)/963)*s)*u2_4+(((23:ℝ)/44)+((-1:ℝ)/22)*s)*z0+((1:ℝ)/4)*z3+(((23:ℝ)/132)+((-1:ℝ)/66)*s)*z4+((1:ℝ)/12)*z5):=by convert LB using 1 <;> ring
  have H:=fourth_low_shift_hidden_jet s hr sl su g U0 U1 U2 pL pC pH p p0 cg gz cpL cpC cpH cp0 tr0 cU0 cU1 cU2 da dl dc dq dh kap a0shift a1shift lam0 lam1 lam2 u0_0 u0_1 u0_2 u0_3 u0_4 u1_0 u1_1 u1_2 u1_3 u1_4 u2_0 u2_1 u2_2 u2_3 u2_4 g3 g1 g0 g2 g6 g4 g5 g7 g8 z0 z1 z2 z3 z4 z5 z6 z7 hp pp ha0 ha1 tlL trL tlC trC tlH trH hu0_0 hu0_1 hu0_2 hu0_3 hu0_4 hu1_0 hu1_1 hu1_2 hu1_3 hu1_4 hu2_0 hu2_1 hu2_2 hu2_3 hu2_4 hg3 hg1 hg0 hg2 hg6 hg4 hg5 hg7 hg8 hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7
  have R:=fourth_low_shift_revealed_jet s hr sl su g U0 U1 U2 pL pC pH p p0 cg gz cpL cpC cpH cp0 tr0 cU0 cU1 cU2 da dl dc dq dh kap a0shift a1shift lam0 lam1 lam2 u0_0 u0_1 u0_2 u0_3 u0_4 u1_0 u1_1 u1_2 u1_3 u1_4 u2_0 u2_1 u2_2 u2_3 u2_4 g3 g1 g0 g2 g6 g4 g5 g7 g8 z0 z1 z2 z3 z4 z5 z6 z7 hp pp ha0 ha1 tlL trL tlC trC tlH trH hu0_0 hu0_1 hu0_2 hu0_3 hu0_4 hu1_0 hu1_1 hu1_2 hu1_3 hu1_4 hu2_0 hu2_1 hu2_2 hu2_3 hu2_4 hg3 hg1 hg0 hg2 hg6 hg4 hg5 hg7 hg8 hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7
  have T:=rightJet_sub H (rightJet_mul (rightJet_const ((267+4*s)/321)) R)
  have F:RightJet (fun e=>h4F (lowShiftMixA s da p p0 U0 lam0 e) (spreadMixB s dq pL pC U1 lam1 e) (spreadMixC pH U2 lam2 e) (jointStageD g e) - (267+4*s)/321*r4F (lowShiftMixA s da p p0 U0 lam0 e) (spreadMixB s dq pL pC U1 lam1 e) (spreadMixC pH U2 lam2 e) (jointStageD g e)) 0 ((((-1423:ℝ)/3531)+((233:ℝ)/10593)*s)*da+(((-1432:ℝ)/3531)+((38:ℝ)/1177)*s)*dc+(((-670:ℝ)/1177)+((137:ℝ)/3531)*s)*dh+(((398:ℝ)/3531)+((-27:ℝ)/1177)*s)*dl+(((-271:ℝ)/4494)+((-65:ℝ)/6741)*s)*dq+(((-3913:ℝ)/28248)+((5:ℝ)/2354)*s)*g0+(((-89:ℝ)/2568)+((-1:ℝ)/1926)*s)*g1+((1:ℝ)/12)*g2+(((-2263:ℝ)/14124)+((299:ℝ)/21186)*s)*g4+((1:ℝ)/4)*g5+(((-89:ℝ)/1284)+((-1:ℝ)/963)*s)*g6+(((-89:ℝ)/856)+((-1:ℝ)/642)*s)*g7+(((-89:ℝ)/2568)+((-1:ℝ)/1926)*s)*g8+(((-383:ℝ)/3531)+((515:ℝ)/21186)*s)*kap+(((49996:ℝ)/24717)+((-1570:ℝ)/8239)*s)*lam0+(((1627:ℝ)/4494)+((-157:ℝ)/6741)*s)*lam1+(((6733:ℝ)/49434)+((-985:ℝ)/148302)*s)*lam2+(((-89:ℝ)/642)+((-2:ℝ)/963)*s)*u0_1+(((-1621:ℝ)/3531)+((277:ℝ)/10593)*s)*u0_2+((1:ℝ)/3)*u0_3+(((-89:ℝ)/642)+((-2:ℝ)/963)*s)*u0_4+(((-89:ℝ)/642)+((-2:ℝ)/963)*s)*u1_0+(((-71:ℝ)/642)+((-4:ℝ)/963)*s)*u1_2+((1:ℝ)/3)*u1_3+(((-89:ℝ)/642)+((-2:ℝ)/963)*s)*u1_4+(((-917:ℝ)/2354)+((377:ℝ)/10593)*s)*u2_0+(((-244:ℝ)/3531)+((26:ℝ)/3531)*s)*u2_1+(((-71:ℝ)/642)+((-4:ℝ)/963)*s)*u2_2+((1:ℝ)/3)*u2_3+(((-89:ℝ)/642)+((-2:ℝ)/963)*s)*u2_4+(((23:ℝ)/44)+((-1:ℝ)/22)*s)*z0+((1:ℝ)/4)*z3+(((23:ℝ)/132)+((-1:ℝ)/66)*s)*z4+((1:ℝ)/12)*z5):=by
    refine rightJet_rebase T ?_ ?_
    · ring_nf <;> try rw [hr] <;> ring
    · ring_nf <;> try rw [hr] <;> ring
  refine ⟨((((-1423:ℝ)/3531)+((233:ℝ)/10593)*s)*da+(((-1432:ℝ)/3531)+((38:ℝ)/1177)*s)*dc+(((-670:ℝ)/1177)+((137:ℝ)/3531)*s)*dh+(((398:ℝ)/3531)+((-27:ℝ)/1177)*s)*dl+(((-271:ℝ)/4494)+((-65:ℝ)/6741)*s)*dq+(((-3913:ℝ)/28248)+((5:ℝ)/2354)*s)*g0+(((-89:ℝ)/2568)+((-1:ℝ)/1926)*s)*g1+((1:ℝ)/12)*g2+(((-2263:ℝ)/14124)+((299:ℝ)/21186)*s)*g4+((1:ℝ)/4)*g5+(((-89:ℝ)/1284)+((-1:ℝ)/963)*s)*g6+(((-89:ℝ)/856)+((-1:ℝ)/642)*s)*g7+(((-89:ℝ)/2568)+((-1:ℝ)/1926)*s)*g8+(((-383:ℝ)/3531)+((515:ℝ)/21186)*s)*kap+(((49996:ℝ)/24717)+((-1570:ℝ)/8239)*s)*lam0+(((1627:ℝ)/4494)+((-157:ℝ)/6741)*s)*lam1+(((6733:ℝ)/49434)+((-985:ℝ)/148302)*s)*lam2+(((-89:ℝ)/642)+((-2:ℝ)/963)*s)*u0_1+(((-1621:ℝ)/3531)+((277:ℝ)/10593)*s)*u0_2+((1:ℝ)/3)*u0_3+(((-89:ℝ)/642)+((-2:ℝ)/963)*s)*u0_4+(((-89:ℝ)/642)+((-2:ℝ)/963)*s)*u1_0+(((-71:ℝ)/642)+((-4:ℝ)/963)*s)*u1_2+((1:ℝ)/3)*u1_3+(((-89:ℝ)/642)+((-2:ℝ)/963)*s)*u1_4+(((-917:ℝ)/2354)+((377:ℝ)/10593)*s)*u2_0+(((-244:ℝ)/3531)+((26:ℝ)/3531)*s)*u2_1+(((-71:ℝ)/642)+((-4:ℝ)/963)*s)*u2_2+((1:ℝ)/3)*u2_3+(((-89:ℝ)/642)+((-2:ℝ)/963)*s)*u2_4+(((23:ℝ)/44)+((-1:ℝ)/22)*s)*z0+((1:ℝ)/4)*z3+(((23:ℝ)/132)+((-1:ℝ)/66)*s)*z4+((1:ℝ)/12)*z5),B,?_,?_⟩
  · simpa only [sub_zero] using F.2
  · convert R.1 using 1 <;> dsimp [s] <;> ring
#print axioms fourth_low_shift_right_gap
end
end OrderValue
