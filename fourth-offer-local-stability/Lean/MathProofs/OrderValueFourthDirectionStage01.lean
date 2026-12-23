import MathProofs.OrderValueFourthDirectionBase
namespace OrderValue
noncomputable section
set_option maxHeartbeats 1500000
theorem fourth_stage_e008 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirB s) ((1:ℝ))=((((557:ℝ)/77)+((-47:ℝ)/77)*s)):=by
  unfold dirB dirQ dirLow dirHigh
  rw [max_eq_right (show (((24:ℝ)/7)+((-2:ℝ)/7)*s)≤((1:ℝ)) from by linarith only [sl,su])]
  rw [max_eq_left (show ((1:ℝ))≤(((19:ℝ)/7)+((-1:ℝ)/7)*s) from by linarith only [sl,su])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e009 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirB s) ((0:ℝ)+(1:ℝ)*(u (0:ℝ)))=((((-5:ℝ)/7)+((1:ℝ)/7)*s)):=by
  have e009c0:0≤(1:ℝ):=by linarith only [sl,su]
  have e009t0:0≤(0:ℝ):=by linarith only [sl,su]
  have e009l0:0≤(1:ℝ)*(u (0:ℝ)):=mul_nonneg e009c0 (bu _ e009t0).1
  have e009h0:(1:ℝ)*(u (0:ℝ))≤(1:ℝ)*(1/4):=mul_le_mul_of_nonneg_left (bu _ e009t0).2 e009c0
  have e009lo:0≤((0:ℝ)+(1:ℝ)*(u (0:ℝ))):=by linarith only [e009l0]
  have e009hi:((0:ℝ)+(1:ℝ)*(u (0:ℝ)))≤(1:ℝ)/4:=by linarith only [sl,su,e009h0]
  unfold dirB dirQ dirLow dirHigh
  rw [max_eq_left (show ((0:ℝ)+(1:ℝ)*(u (0:ℝ)))≤(((24:ℝ)/7)+((-2:ℝ)/7)*s) from by linarith only [sl,su,e009hi])]
  rw [max_eq_left (show ((0:ℝ)+(1:ℝ)*(u (0:ℝ)))≤(((19:ℝ)/7)+((-1:ℝ)/7)*s) from by linarith only [sl,su,e009hi])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e010 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirC) ((((24:ℝ)/7)+((-2:ℝ)/7)*s))=((1:ℝ)):=by
  unfold dirC
  rw [max_eq_left (show ((((24:ℝ)/7)+((-2:ℝ)/7)*s))≤(1:ℝ) from by linarith only [sl,su])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e011 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirC) ((((-5:ℝ)/7)+((1:ℝ)/7)*s))=((1:ℝ)):=by
  unfold dirC
  rw [max_eq_left (show ((((-5:ℝ)/7)+((1:ℝ)/7)*s))≤(1:ℝ) from by linarith only [sl,su])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e012 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirC) ((0:ℝ)+(1:ℝ)*(u (0:ℝ)))=((1:ℝ)):=by
  have e012c0:0≤(1:ℝ):=by linarith only [sl,su]
  have e012t0:0≤(0:ℝ):=by linarith only [sl,su]
  have e012l0:0≤(1:ℝ)*(u (0:ℝ)):=mul_nonneg e012c0 (bu _ e012t0).1
  have e012h0:(1:ℝ)*(u (0:ℝ))≤(1:ℝ)*(1/4):=mul_le_mul_of_nonneg_left (bu _ e012t0).2 e012c0
  have e012lo:0≤((0:ℝ)+(1:ℝ)*(u (0:ℝ))):=by linarith only [e012l0]
  have e012hi:((0:ℝ)+(1:ℝ)*(u (0:ℝ)))≤(1:ℝ)/4:=by linarith only [sl,su,e012h0]
  unfold dirC
  rw [max_eq_left (show ((0:ℝ)+(1:ℝ)*(u (0:ℝ)))≤(1:ℝ) from by linarith only [sl,su,e012hi])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e013 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirD u) ((((24:ℝ)/7)+((-2:ℝ)/7)*s))=((((24:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s))):=by
  unfold dirD
  ring

theorem fourth_stage_e014 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirD u) ((((-5:ℝ)/7)+((1:ℝ)/7)*s))=((((-5:ℝ)/7)+((1:ℝ)/7)*s)+(1:ℝ)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s))):=by
  unfold dirD
  ring

theorem fourth_stage_e015 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirD u) ((1:ℝ))=((1:ℝ)+(1:ℝ)*(u (1:ℝ))):=by
  unfold dirD
  ring


end
end OrderValue
