import MathProofs.OrderValueActiveSecondOrder.ThirdOrderRefinedParamBound
namespace OrderValue
namespace HeterogeneousSure
noncomputable section
set_option maxHeartbeats 1500000

/-- For the third-order witness scaling, the transition penalty is uniformly
bounded. In particular the harmonic log factor may be replaced by an
absolute constant. The large constant is only a rate bound. -/
theorem clipped_transition_constant (w t a k:ℝ)(w4:4≤w)
    (tl:w^2/4≤t)(tu:t≤w^2)(al:w^3/2≤a+1)(au:a+2≤2*w^3)
    (kn:0≤k)(ku:k≤w)(kl:w≤k+1):
    k*(w^4+1)/(t*(a+1))+
      6*((w^4+1)*(w^4+2)*(w^4+3))/(t*((a+1)*(a+2)*(a+3)))/(k+1)
      ≤20000*((w^4+1)*(w^4+2))/(2*t*(a+1)*(a+2)):=by
  have wp:0<w:=by linarith
  have w2:16≤w^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr w4) (show 0≤w+4 by linarith)]
  have w3:64≤w^3:=by nlinarith only [mul_nonneg (sub_nonneg.mpr w4) (show 0≤w^2+4*w+16 by positivity)]
  have w4':256≤w^4:=by nlinarith only [mul_nonneg (sub_nonneg.mpr w2) (show 0≤w^2+16 by positivity)]
  have tp:0<t:=lt_of_lt_of_le (by positivity) tl
  have ap:0<a+1:=lt_of_lt_of_le (by positivity) al
  have ap2:0<a+2:=by linarith
  have ap3:0<a+3:=by linarith
  have kp:0<k+1:=by linarith
  have H1:(k*(w^4+1)/(t*(a+1)))≤16:=by
    apply (div_le_iff₀ (mul_pos tp ap)).mpr
    have I:k*(w^4+1)≤w*(2*w^4):=mul_le_mul ku (by linarith) (by positivity) wp.le
    have J:(w^2/4)*(w^3/2)≤t*(a+1):=mul_le_mul tl al (by positivity) tp.le
    nlinarith only [I,J]
  have H2:6*((w^4+1)*(w^4+2)*(w^4+3))/(t*((a+1)*(a+2)*(a+3)))/(k+1)≤1536:=by
    apply (div_le_iff₀ kp).mpr
    apply (div_le_iff₀ (mul_pos tp (mul_pos (mul_pos ap ap2) ap3))).mpr
    have I:(w^4+1)*(w^4+2)≤(2*w^4)*(2*w^4):=mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have I2:((w^4+1)*(w^4+2))*(w^4+3)≤(2*w^4)*(2*w^4)*(2*w^4):=mul_le_mul I (by linarith) (by positivity) (by positivity)
    have J:(w^3/2)*(w^3/2)≤(a+1)*(a+2):=mul_le_mul al (by linarith) (by positivity) ap.le
    have J2:(w^3/2)*(w^3/2)*(w^3/2)≤(a+1)*(a+2)*(a+3):=mul_le_mul J (by linarith) (by positivity) (by positivity)
    have J3:(w^2/4)*((w^3/2)*(w^3/2)*(w^3/2))≤t*((a+1)*(a+2)*(a+3)):=mul_le_mul tl J2 (by positivity) tp.le
    have J4:w*((w^2/4)*((w^3/2)*(w^3/2)*(w^3/2)))≤(k+1)*(t*((a+1)*(a+2)*(a+3))):=mul_le_mul kl J3 (by positivity) kp.le
    nlinarith only [I2,J4]
  have H3:1/8≤((w^4+1)*(w^4+2))/(2*t*(a+1)*(a+2)):=by
    apply (le_div_iff₀ (by positivity)).mpr
    have I:w^4*w^4≤(w^4+1)*(w^4+2):=mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have J:t*(a+1)≤w^2*(2*w^3):=mul_le_mul tu (by linarith) ap.le (by positivity)
    have J2:t*(a+1)*(a+2)≤w^2*(2*w^3)*(2*w^3):=mul_le_mul J au ap2.le (by positivity)
    nlinarith only [I,J2]
  have H4:=mul_le_mul_of_nonneg_left H3 (by norm_num : (0:ℝ)≤20000)
  calc
    _≤16+1536:=add_le_add H1 H2
    _≤2500:=by norm_num
    _≤_:=by convert H4 using 1 <;> ring

#print axioms clipped_transition_constant
end
end HeterogeneousSure
end OrderValue
