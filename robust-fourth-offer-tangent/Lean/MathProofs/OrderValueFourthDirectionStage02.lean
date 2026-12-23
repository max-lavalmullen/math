import MathProofs.OrderValueFourthDirectionBase
namespace OrderValue
noncomputable section
set_option maxHeartbeats 1500000
theorem fourth_stage_e016 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirA s) ((((557:ℝ)/77)+((-47:ℝ)/77)*s))=((((821:ℝ)/77)+((-69:ℝ)/77)*s)):=by
  unfold dirA dirLow
  ring

theorem fourth_stage_e017 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirA s) ((((-5:ℝ)/7)+((1:ℝ)/7)*s))=((((19:ℝ)/7)+((-1:ℝ)/7)*s)):=by
  unfold dirA dirLow
  ring

theorem fourth_stage_e018 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirA s) ((1:ℝ))=((((31:ℝ)/7)+((-2:ℝ)/7)*s)):=by
  unfold dirA dirLow
  ring

theorem fourth_stage_e019 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirA s) ((1:ℝ))=((((31:ℝ)/7)+((-2:ℝ)/7)*s)):=by
  unfold dirA dirLow
  ring

theorem fourth_stage_e020 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirA s) ((((-5:ℝ)/7)+((1:ℝ)/7)*s)+(1:ℝ)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s)))=((((19:ℝ)/7)+((-1:ℝ)/7)*s)+(1:ℝ)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s))):=by
  unfold dirA dirLow
  ring

theorem fourth_stage_e021 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirA s) ((1:ℝ)+(1:ℝ)*(u (1:ℝ)))=((((31:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (1:ℝ))):=by
  unfold dirA dirLow
  ring

theorem fourth_stage_e022 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirB s) ((((31:ℝ)/7)+((-2:ℝ)/7)*s))=((((31:ℝ)/7)+((-2:ℝ)/7)*s)):=by
  unfold dirB dirQ dirLow dirHigh
  rw [max_eq_right (show (((24:ℝ)/7)+((-2:ℝ)/7)*s)≤((((31:ℝ)/7)+((-2:ℝ)/7)*s)) from by linarith only [sl,su])]
  rw [max_eq_right (show (((19:ℝ)/7)+((-1:ℝ)/7)*s)≤((((31:ℝ)/7)+((-2:ℝ)/7)*s)) from by linarith only [sl,su])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e023 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirB s) ((((24:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (0:ℝ)))=((((-5:ℝ)/7)+((1:ℝ)/7)*s)+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*(u (0:ℝ))):=by
  have e023c0:0≤(1:ℝ):=by linarith only [sl,su]
  have e023t0:0≤(0:ℝ):=by linarith only [sl,su]
  have e023l0:0≤(1:ℝ)*(u (0:ℝ)):=mul_nonneg e023c0 (bu _ e023t0).1
  have e023h0:(1:ℝ)*(u (0:ℝ))≤(1:ℝ)*(1/4):=mul_le_mul_of_nonneg_left (bu _ e023t0).2 e023c0
  have e023lo:0≤((0:ℝ)+(1:ℝ)*(u (0:ℝ))):=by linarith only [e023l0]
  have e023hi:((0:ℝ)+(1:ℝ)*(u (0:ℝ)))≤(1:ℝ)/4:=by linarith only [sl,su,e023h0]
  unfold dirB dirQ dirLow dirHigh
  rw [max_eq_right (show (((24:ℝ)/7)+((-2:ℝ)/7)*s)≤((((24:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (0:ℝ))) from by linarith only [sl,su,e023lo])]
  rw [max_eq_left (show ((((24:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (0:ℝ)))≤(((19:ℝ)/7)+((-1:ℝ)/7)*s) from by linarith only [sl,su,e023hi])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)


end
end OrderValue
