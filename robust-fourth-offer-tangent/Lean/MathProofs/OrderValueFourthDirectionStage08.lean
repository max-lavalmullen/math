import MathProofs.OrderValueFourthDirectionBase
namespace OrderValue
noncomputable section
set_option maxHeartbeats 1500000
theorem fourth_stage_e064 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirA s) ((((317:ℝ)/77)+((-47:ℝ)/154)*s))=((((83:ℝ)/11)+((-13:ℝ)/22)*s)):=by
  unfold dirA dirLow
  ring

theorem fourth_stage_e065 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirB s) ((((19:ℝ)/7)+((-1:ℝ)/7)*s))=((((19:ℝ)/7)+((-1:ℝ)/7)*s)):=by
  unfold dirB dirQ dirLow dirHigh
  rw [max_eq_right (show (((24:ℝ)/7)+((-2:ℝ)/7)*s)≤((((19:ℝ)/7)+((-1:ℝ)/7)*s)) from by linarith only [sl,su])]
  rw [max_eq_right (show (((19:ℝ)/7)+((-1:ℝ)/7)*s)≤((((19:ℝ)/7)+((-1:ℝ)/7)*s)) from by linarith only [sl,su])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e066 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirC) ((1:ℝ))=((1:ℝ)):=by
  unfold dirC
  rw [max_eq_right (show (1:ℝ)≤((1:ℝ)) from by linarith only [sl,su])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e067 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirA s) ((((-5:ℝ)/7)+((1:ℝ)/7)*s)+((1:ℝ)/2)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s)))=((((19:ℝ)/7)+((-1:ℝ)/7)*s)+((1:ℝ)/2)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s))):=by
  unfold dirA dirLow
  ring

theorem fourth_stage_e068 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirB s) ((((24:ℝ)/7)+((-2:ℝ)/7)*s)+((1:ℝ)/2)*(u (0:ℝ))+((1:ℝ)/2)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s)))=((((-5:ℝ)/7)+((1:ℝ)/7)*s)+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*(u (0:ℝ))+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s))):=by
  have e068c0:0≤((1:ℝ)/2):=by linarith only [sl,su]
  have e068t0:0≤(0:ℝ):=by linarith only [sl,su]
  have e068l0:0≤((1:ℝ)/2)*(u (0:ℝ)):=mul_nonneg e068c0 (bu _ e068t0).1
  have e068h0:((1:ℝ)/2)*(u (0:ℝ))≤((1:ℝ)/2)*(1/4):=mul_le_mul_of_nonneg_left (bu _ e068t0).2 e068c0
  have e068c1:0≤((1:ℝ)/2):=by linarith only [sl,su]
  have e068t1:0≤(((24:ℝ)/7)+((-2:ℝ)/7)*s):=by linarith only [sl,su]
  have e068l1:0≤((1:ℝ)/2)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s)):=mul_nonneg e068c1 (bu _ e068t1).1
  have e068h1:((1:ℝ)/2)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s))≤((1:ℝ)/2)*(1/4):=mul_le_mul_of_nonneg_left (bu _ e068t1).2 e068c1
  have e068lo:0≤((0:ℝ)+((1:ℝ)/2)*(u (0:ℝ))+((1:ℝ)/2)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s))):=by linarith only [e068l0,e068l1]
  have e068hi:((0:ℝ)+((1:ℝ)/2)*(u (0:ℝ))+((1:ℝ)/2)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s)))≤(1:ℝ)/4:=by linarith only [sl,su,e068h0,e068h1]
  unfold dirB dirQ dirLow dirHigh
  rw [max_eq_right (show (((24:ℝ)/7)+((-2:ℝ)/7)*s)≤((((24:ℝ)/7)+((-2:ℝ)/7)*s)+((1:ℝ)/2)*(u (0:ℝ))+((1:ℝ)/2)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s))) from by linarith only [sl,su,e068lo])]
  rw [max_eq_left (show ((((24:ℝ)/7)+((-2:ℝ)/7)*s)+((1:ℝ)/2)*(u (0:ℝ))+((1:ℝ)/2)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s)))≤(((19:ℝ)/7)+((-1:ℝ)/7)*s) from by linarith only [sl,su,e068hi])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e069 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirD u) ((1:ℝ))=((1:ℝ)+(1:ℝ)*(u (1:ℝ))):=by
  unfold dirD
  ring

theorem fourth_stage_e070 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirA s) ((1:ℝ)+((1:ℝ)/2)*(u (1:ℝ)))=((((31:ℝ)/7)+((-2:ℝ)/7)*s)+((1:ℝ)/2)*(u (1:ℝ))):=by
  unfold dirA dirLow
  ring

theorem fourth_stage_e071 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirC) ((((24:ℝ)/7)+((-2:ℝ)/7)*s)+((1:ℝ)/2)*(u (0:ℝ))+((1:ℝ)/2)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s)))=((1:ℝ)):=by
  have e071c0:0≤((1:ℝ)/2):=by linarith only [sl,su]
  have e071t0:0≤(0:ℝ):=by linarith only [sl,su]
  have e071l0:0≤((1:ℝ)/2)*(u (0:ℝ)):=mul_nonneg e071c0 (bu _ e071t0).1
  have e071h0:((1:ℝ)/2)*(u (0:ℝ))≤((1:ℝ)/2)*(1/4):=mul_le_mul_of_nonneg_left (bu _ e071t0).2 e071c0
  have e071c1:0≤((1:ℝ)/2):=by linarith only [sl,su]
  have e071t1:0≤(((24:ℝ)/7)+((-2:ℝ)/7)*s):=by linarith only [sl,su]
  have e071l1:0≤((1:ℝ)/2)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s)):=mul_nonneg e071c1 (bu _ e071t1).1
  have e071h1:((1:ℝ)/2)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s))≤((1:ℝ)/2)*(1/4):=mul_le_mul_of_nonneg_left (bu _ e071t1).2 e071c1
  have e071lo:0≤((0:ℝ)+((1:ℝ)/2)*(u (0:ℝ))+((1:ℝ)/2)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s))):=by linarith only [e071l0,e071l1]
  have e071hi:((0:ℝ)+((1:ℝ)/2)*(u (0:ℝ))+((1:ℝ)/2)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s)))≤(1:ℝ)/4:=by linarith only [sl,su,e071h0,e071h1]
  unfold dirC
  rw [max_eq_left (show ((((24:ℝ)/7)+((-2:ℝ)/7)*s)+((1:ℝ)/2)*(u (0:ℝ))+((1:ℝ)/2)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s)))≤(1:ℝ) from by linarith only [sl,su,e071hi])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)


end
end OrderValue
