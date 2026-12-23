import MathProofs.OrderValueFourthDirectionBase
namespace OrderValue
noncomputable section
set_option maxHeartbeats 1500000
theorem fourth_stage_e000 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirA s) ((0:ℝ))=((((24:ℝ)/7)+((-2:ℝ)/7)*s)):=by
  unfold dirA dirLow
  ring

theorem fourth_stage_e001 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirB s) ((0:ℝ))=((((-5:ℝ)/7)+((1:ℝ)/7)*s)):=by
  unfold dirB dirQ dirLow dirHigh
  rw [max_eq_left (show ((0:ℝ))≤(((24:ℝ)/7)+((-2:ℝ)/7)*s) from by linarith only [sl,su])]
  rw [max_eq_left (show ((0:ℝ))≤(((19:ℝ)/7)+((-1:ℝ)/7)*s) from by linarith only [sl,su])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e002 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirC) ((0:ℝ))=((1:ℝ)):=by
  unfold dirC
  rw [max_eq_left (show ((0:ℝ))≤(1:ℝ) from by linarith only [sl,su])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e003 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirD u) ((0:ℝ))=((0:ℝ)+(1:ℝ)*(u (0:ℝ))):=by
  unfold dirD
  ring

theorem fourth_stage_e004 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirA s) ((((-5:ℝ)/7)+((1:ℝ)/7)*s))=((((19:ℝ)/7)+((-1:ℝ)/7)*s)):=by
  unfold dirA dirLow
  ring

theorem fourth_stage_e005 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirA s) ((1:ℝ))=((((31:ℝ)/7)+((-2:ℝ)/7)*s)):=by
  unfold dirA dirLow
  ring

theorem fourth_stage_e006 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirA s) ((0:ℝ)+(1:ℝ)*(u (0:ℝ)))=((((24:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (0:ℝ))):=by
  unfold dirA dirLow
  ring

theorem fourth_stage_e007 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirB s) ((((24:ℝ)/7)+((-2:ℝ)/7)*s))=((((-5:ℝ)/7)+((1:ℝ)/7)*s)):=by
  unfold dirB dirQ dirLow dirHigh
  rw [max_eq_right (show (((24:ℝ)/7)+((-2:ℝ)/7)*s)≤((((24:ℝ)/7)+((-2:ℝ)/7)*s)) from by linarith only [sl,su])]
  rw [max_eq_left (show ((((24:ℝ)/7)+((-2:ℝ)/7)*s))≤(((19:ℝ)/7)+((-1:ℝ)/7)*s) from by linarith only [sl,su])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)


end
end OrderValue
