import MathProofs.OrderValueFourthDirectionBase
namespace OrderValue
noncomputable section
set_option maxHeartbeats 1500000
theorem fourth_stage_e048 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirB s) ((1:ℝ))=((((557:ℝ)/77)+((-47:ℝ)/77)*s)):=by
  unfold dirB dirQ dirLow dirHigh
  rw [max_eq_right (show (((24:ℝ)/7)+((-2:ℝ)/7)*s)≤((1:ℝ)) from by linarith only [sl,su])]
  rw [max_eq_left (show ((1:ℝ))≤(((19:ℝ)/7)+((-1:ℝ)/7)*s) from by linarith only [sl,su])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e049 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirB s) ((1:ℝ))=((((557:ℝ)/77)+((-47:ℝ)/77)*s)):=by
  unfold dirB dirQ dirLow dirHigh
  rw [max_eq_right (show (((24:ℝ)/7)+((-2:ℝ)/7)*s)≤((1:ℝ)) from by linarith only [sl,su])]
  rw [max_eq_left (show ((1:ℝ))≤(((19:ℝ)/7)+((-1:ℝ)/7)*s) from by linarith only [sl,su])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e050 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirB s) ((((31:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (((31:ℝ)/7)+((-2:ℝ)/7)*s)))=((((31:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (((31:ℝ)/7)+((-2:ℝ)/7)*s))):=by
  have e050c0:0≤(1:ℝ):=by linarith only [sl,su]
  have e050t0:0≤(((31:ℝ)/7)+((-2:ℝ)/7)*s):=by linarith only [sl,su]
  have e050l0:0≤(1:ℝ)*(u (((31:ℝ)/7)+((-2:ℝ)/7)*s)):=mul_nonneg e050c0 (bu _ e050t0).1
  have e050h0:(1:ℝ)*(u (((31:ℝ)/7)+((-2:ℝ)/7)*s))≤(1:ℝ)*(1/4):=mul_le_mul_of_nonneg_left (bu _ e050t0).2 e050c0
  have e050lo:0≤((0:ℝ)+(1:ℝ)*(u (((31:ℝ)/7)+((-2:ℝ)/7)*s))):=by linarith only [e050l0]
  have e050hi:((0:ℝ)+(1:ℝ)*(u (((31:ℝ)/7)+((-2:ℝ)/7)*s)))≤(1:ℝ)/4:=by linarith only [sl,su,e050h0]
  unfold dirB dirQ dirLow dirHigh
  rw [max_eq_right (show (((24:ℝ)/7)+((-2:ℝ)/7)*s)≤((((31:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (((31:ℝ)/7)+((-2:ℝ)/7)*s))) from by linarith only [sl,su,e050lo])]
  rw [max_eq_right (show (((19:ℝ)/7)+((-1:ℝ)/7)*s)≤((((31:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (((31:ℝ)/7)+((-2:ℝ)/7)*s))) from by linarith only [sl,su,e050lo])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e051 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirB s) ((1:ℝ)+(1:ℝ)*(u (1:ℝ)))=((((557:ℝ)/77)+((-47:ℝ)/77)*s)+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*(u (1:ℝ))):=by
  have e051c0:0≤(1:ℝ):=by linarith only [sl,su]
  have e051t0:0≤(1:ℝ):=by linarith only [sl,su]
  have e051l0:0≤(1:ℝ)*(u (1:ℝ)):=mul_nonneg e051c0 (bu _ e051t0).1
  have e051h0:(1:ℝ)*(u (1:ℝ))≤(1:ℝ)*(1/4):=mul_le_mul_of_nonneg_left (bu _ e051t0).2 e051c0
  have e051lo:0≤((0:ℝ)+(1:ℝ)*(u (1:ℝ))):=by linarith only [e051l0]
  have e051hi:((0:ℝ)+(1:ℝ)*(u (1:ℝ)))≤(1:ℝ)/4:=by linarith only [sl,su,e051h0]
  unfold dirB dirQ dirLow dirHigh
  rw [max_eq_right (show (((24:ℝ)/7)+((-2:ℝ)/7)*s)≤((1:ℝ)+(1:ℝ)*(u (1:ℝ))) from by linarith only [sl,su,e051lo])]
  rw [max_eq_left (show ((1:ℝ)+(1:ℝ)*(u (1:ℝ)))≤(((19:ℝ)/7)+((-1:ℝ)/7)*s) from by linarith only [sl,su,e051hi])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e052 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirC) ((((19:ℝ)/7)+((-1:ℝ)/7)*s))=((((19:ℝ)/7)+((-1:ℝ)/7)*s)):=by
  unfold dirC
  rw [max_eq_right (show (1:ℝ)≤((((19:ℝ)/7)+((-1:ℝ)/7)*s)) from by linarith only [sl,su])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e053 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirC) ((((19:ℝ)/7)+((-1:ℝ)/7)*s)+(1:ℝ)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s)))=((((19:ℝ)/7)+((-1:ℝ)/7)*s)+(1:ℝ)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s))):=by
  have e053c0:0≤(1:ℝ):=by linarith only [sl,su]
  have e053t0:0≤(((-5:ℝ)/7)+((1:ℝ)/7)*s):=by linarith only [sl,su]
  have e053l0:0≤(1:ℝ)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s)):=mul_nonneg e053c0 (bu _ e053t0).1
  have e053h0:(1:ℝ)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s))≤(1:ℝ)*(1/4):=mul_le_mul_of_nonneg_left (bu _ e053t0).2 e053c0
  have e053lo:0≤((0:ℝ)+(1:ℝ)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s))):=by linarith only [e053l0]
  have e053hi:((0:ℝ)+(1:ℝ)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s)))≤(1:ℝ)/4:=by linarith only [sl,su,e053h0]
  unfold dirC
  rw [max_eq_right (show (1:ℝ)≤((((19:ℝ)/7)+((-1:ℝ)/7)*s)+(1:ℝ)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s))) from by linarith only [sl,su,e053lo])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e054 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirC) ((((-5:ℝ)/7)+((1:ℝ)/7)*s)+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*(u (0:ℝ)))=((1:ℝ)):=by
  have e054c0:0≤(((-12:ℝ)/11)+((2:ℝ)/11)*s):=by linarith only [sl,su]
  have e054t0:0≤(0:ℝ):=by linarith only [sl,su]
  have e054l0:0≤(((-12:ℝ)/11)+((2:ℝ)/11)*s)*(u (0:ℝ)):=mul_nonneg e054c0 (bu _ e054t0).1
  have e054h0:(((-12:ℝ)/11)+((2:ℝ)/11)*s)*(u (0:ℝ))≤(((-12:ℝ)/11)+((2:ℝ)/11)*s)*(1/4):=mul_le_mul_of_nonneg_left (bu _ e054t0).2 e054c0
  have e054lo:0≤((0:ℝ)+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*(u (0:ℝ))):=by linarith only [e054l0]
  have e054hi:((0:ℝ)+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*(u (0:ℝ)))≤(1:ℝ)/4:=by linarith only [sl,su,e054h0]
  unfold dirC
  rw [max_eq_left (show ((((-5:ℝ)/7)+((1:ℝ)/7)*s)+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*(u (0:ℝ)))≤(1:ℝ) from by linarith only [sl,su,e054hi])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e055 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirC) ((((-5:ℝ)/7)+((1:ℝ)/7)*s)+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s)))=((1:ℝ)):=by
  have e055c0:0≤(((-12:ℝ)/11)+((2:ℝ)/11)*s):=by linarith only [sl,su]
  have e055t0:0≤(((24:ℝ)/7)+((-2:ℝ)/7)*s):=by linarith only [sl,su]
  have e055l0:0≤(((-12:ℝ)/11)+((2:ℝ)/11)*s)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s)):=mul_nonneg e055c0 (bu _ e055t0).1
  have e055h0:(((-12:ℝ)/11)+((2:ℝ)/11)*s)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s))≤(((-12:ℝ)/11)+((2:ℝ)/11)*s)*(1/4):=mul_le_mul_of_nonneg_left (bu _ e055t0).2 e055c0
  have e055lo:0≤((0:ℝ)+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s))):=by linarith only [e055l0]
  have e055hi:((0:ℝ)+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s)))≤(1:ℝ)/4:=by linarith only [sl,su,e055h0]
  unfold dirC
  rw [max_eq_left (show ((((-5:ℝ)/7)+((1:ℝ)/7)*s)+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s)))≤(1:ℝ) from by linarith only [sl,su,e055hi])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)


end
end OrderValue
