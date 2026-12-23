import MathProofs.OrderValueFourthDirectionBase
namespace OrderValue
noncomputable section
set_option maxHeartbeats 1500000
theorem fourth_stage_e040 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirA s) ((((557:ℝ)/77)+((-47:ℝ)/77)*s))=((((821:ℝ)/77)+((-69:ℝ)/77)*s)):=by
  unfold dirA dirLow
  ring

theorem fourth_stage_e041 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirA s) ((((557:ℝ)/77)+((-47:ℝ)/77)*s)+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*(u (1:ℝ)))=((((821:ℝ)/77)+((-69:ℝ)/77)*s)+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*(u (1:ℝ))):=by
  unfold dirA dirLow
  ring

theorem fourth_stage_e042 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirA s) ((1:ℝ))=((((31:ℝ)/7)+((-2:ℝ)/7)*s)):=by
  unfold dirA dirLow
  ring

theorem fourth_stage_e043 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirA s) ((1:ℝ))=((((31:ℝ)/7)+((-2:ℝ)/7)*s)):=by
  unfold dirA dirLow
  ring

theorem fourth_stage_e044 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirA s) ((((557:ℝ)/77)+((-47:ℝ)/77)*s)+(1:ℝ)*(u (((557:ℝ)/77)+((-47:ℝ)/77)*s)))=((((821:ℝ)/77)+((-69:ℝ)/77)*s)+(1:ℝ)*(u (((557:ℝ)/77)+((-47:ℝ)/77)*s))):=by
  unfold dirA dirLow
  ring

theorem fourth_stage_e045 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirA s) ((1:ℝ)+(1:ℝ)*(u (1:ℝ)))=((((31:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (1:ℝ))):=by
  unfold dirA dirLow
  ring

theorem fourth_stage_e046 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirB s) ((((31:ℝ)/7)+((-2:ℝ)/7)*s))=((((31:ℝ)/7)+((-2:ℝ)/7)*s)):=by
  unfold dirB dirQ dirLow dirHigh
  rw [max_eq_right (show (((24:ℝ)/7)+((-2:ℝ)/7)*s)≤((((31:ℝ)/7)+((-2:ℝ)/7)*s)) from by linarith only [sl,su])]
  rw [max_eq_right (show (((19:ℝ)/7)+((-1:ℝ)/7)*s)≤((((31:ℝ)/7)+((-2:ℝ)/7)*s)) from by linarith only [sl,su])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e047 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirB s) ((((31:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (1:ℝ)))=((((31:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (1:ℝ))):=by
  have e047c0:0≤(1:ℝ):=by linarith only [sl,su]
  have e047t0:0≤(1:ℝ):=by linarith only [sl,su]
  have e047l0:0≤(1:ℝ)*(u (1:ℝ)):=mul_nonneg e047c0 (bu _ e047t0).1
  have e047h0:(1:ℝ)*(u (1:ℝ))≤(1:ℝ)*(1/4):=mul_le_mul_of_nonneg_left (bu _ e047t0).2 e047c0
  have e047lo:0≤((0:ℝ)+(1:ℝ)*(u (1:ℝ))):=by linarith only [e047l0]
  have e047hi:((0:ℝ)+(1:ℝ)*(u (1:ℝ)))≤(1:ℝ)/4:=by linarith only [sl,su,e047h0]
  unfold dirB dirQ dirLow dirHigh
  rw [max_eq_right (show (((24:ℝ)/7)+((-2:ℝ)/7)*s)≤((((31:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (1:ℝ))) from by linarith only [sl,su,e047lo])]
  rw [max_eq_right (show (((19:ℝ)/7)+((-1:ℝ)/7)*s)≤((((31:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (1:ℝ))) from by linarith only [sl,su,e047lo])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)


end
end OrderValue
