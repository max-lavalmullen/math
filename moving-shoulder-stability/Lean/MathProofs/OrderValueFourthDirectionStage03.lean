import MathProofs.OrderValueFourthDirectionBase
namespace OrderValue
noncomputable section
set_option maxHeartbeats 1500000
theorem fourth_stage_e024 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirB s) ((1:ℝ))=((((557:ℝ)/77)+((-47:ℝ)/77)*s)):=by
  unfold dirB dirQ dirLow dirHigh
  rw [max_eq_right (show (((24:ℝ)/7)+((-2:ℝ)/7)*s)≤((1:ℝ)) from by linarith only [sl,su])]
  rw [max_eq_left (show ((1:ℝ))≤(((19:ℝ)/7)+((-1:ℝ)/7)*s) from by linarith only [sl,su])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e025 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirB s) ((1:ℝ))=((((557:ℝ)/77)+((-47:ℝ)/77)*s)):=by
  unfold dirB dirQ dirLow dirHigh
  rw [max_eq_right (show (((24:ℝ)/7)+((-2:ℝ)/7)*s)≤((1:ℝ)) from by linarith only [sl,su])]
  rw [max_eq_left (show ((1:ℝ))≤(((19:ℝ)/7)+((-1:ℝ)/7)*s) from by linarith only [sl,su])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e026 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirB s) ((((24:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s)))=((((-5:ℝ)/7)+((1:ℝ)/7)*s)+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s))):=by
  have e026c0:0≤(1:ℝ):=by linarith only [sl,su]
  have e026t0:0≤(((24:ℝ)/7)+((-2:ℝ)/7)*s):=by linarith only [sl,su]
  have e026l0:0≤(1:ℝ)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s)):=mul_nonneg e026c0 (bu _ e026t0).1
  have e026h0:(1:ℝ)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s))≤(1:ℝ)*(1/4):=mul_le_mul_of_nonneg_left (bu _ e026t0).2 e026c0
  have e026lo:0≤((0:ℝ)+(1:ℝ)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s))):=by linarith only [e026l0]
  have e026hi:((0:ℝ)+(1:ℝ)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s)))≤(1:ℝ)/4:=by linarith only [sl,su,e026h0]
  unfold dirB dirQ dirLow dirHigh
  rw [max_eq_right (show (((24:ℝ)/7)+((-2:ℝ)/7)*s)≤((((24:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s))) from by linarith only [sl,su,e026lo])]
  rw [max_eq_left (show ((((24:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s)))≤(((19:ℝ)/7)+((-1:ℝ)/7)*s) from by linarith only [sl,su,e026hi])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e027 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirB s) ((1:ℝ)+(1:ℝ)*(u (1:ℝ)))=((((557:ℝ)/77)+((-47:ℝ)/77)*s)+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*(u (1:ℝ))):=by
  have e027c0:0≤(1:ℝ):=by linarith only [sl,su]
  have e027t0:0≤(1:ℝ):=by linarith only [sl,su]
  have e027l0:0≤(1:ℝ)*(u (1:ℝ)):=mul_nonneg e027c0 (bu _ e027t0).1
  have e027h0:(1:ℝ)*(u (1:ℝ))≤(1:ℝ)*(1/4):=mul_le_mul_of_nonneg_left (bu _ e027t0).2 e027c0
  have e027lo:0≤((0:ℝ)+(1:ℝ)*(u (1:ℝ))):=by linarith only [e027l0]
  have e027hi:((0:ℝ)+(1:ℝ)*(u (1:ℝ)))≤(1:ℝ)/4:=by linarith only [sl,su,e027h0]
  unfold dirB dirQ dirLow dirHigh
  rw [max_eq_right (show (((24:ℝ)/7)+((-2:ℝ)/7)*s)≤((1:ℝ)+(1:ℝ)*(u (1:ℝ))) from by linarith only [sl,su,e027lo])]
  rw [max_eq_left (show ((1:ℝ)+(1:ℝ)*(u (1:ℝ)))≤(((19:ℝ)/7)+((-1:ℝ)/7)*s) from by linarith only [sl,su,e027hi])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e028 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirC) ((((19:ℝ)/7)+((-1:ℝ)/7)*s))=((((19:ℝ)/7)+((-1:ℝ)/7)*s)):=by
  unfold dirC
  rw [max_eq_right (show (1:ℝ)≤((((19:ℝ)/7)+((-1:ℝ)/7)*s)) from by linarith only [sl,su])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e029 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirC) ((((24:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (0:ℝ)))=((1:ℝ)):=by
  have e029c0:0≤(1:ℝ):=by linarith only [sl,su]
  have e029t0:0≤(0:ℝ):=by linarith only [sl,su]
  have e029l0:0≤(1:ℝ)*(u (0:ℝ)):=mul_nonneg e029c0 (bu _ e029t0).1
  have e029h0:(1:ℝ)*(u (0:ℝ))≤(1:ℝ)*(1/4):=mul_le_mul_of_nonneg_left (bu _ e029t0).2 e029c0
  have e029lo:0≤((0:ℝ)+(1:ℝ)*(u (0:ℝ))):=by linarith only [e029l0]
  have e029hi:((0:ℝ)+(1:ℝ)*(u (0:ℝ)))≤(1:ℝ)/4:=by linarith only [sl,su,e029h0]
  unfold dirC
  rw [max_eq_left (show ((((24:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (0:ℝ)))≤(1:ℝ) from by linarith only [sl,su,e029hi])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e030 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirC) ((((-5:ℝ)/7)+((1:ℝ)/7)*s))=((1:ℝ)):=by
  unfold dirC
  rw [max_eq_left (show ((((-5:ℝ)/7)+((1:ℝ)/7)*s))≤(1:ℝ) from by linarith only [sl,su])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e031 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirC) ((((-5:ℝ)/7)+((1:ℝ)/7)*s))=((1:ℝ)):=by
  unfold dirC
  rw [max_eq_left (show ((((-5:ℝ)/7)+((1:ℝ)/7)*s))≤(1:ℝ) from by linarith only [sl,su])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)


end
end OrderValue
