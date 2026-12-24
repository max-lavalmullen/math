import MathProofs.OrderValueFourthDirectionBase
namespace OrderValue
noncomputable section
set_option maxHeartbeats 1500000
theorem fourth_stage_e032 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirC) ((((24:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s)))=((1:ℝ)):=by
  have e032c0:0≤(1:ℝ):=by linarith only [sl,su]
  have e032t0:0≤(((24:ℝ)/7)+((-2:ℝ)/7)*s):=by linarith only [sl,su]
  have e032l0:0≤(1:ℝ)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s)):=mul_nonneg e032c0 (bu _ e032t0).1
  have e032h0:(1:ℝ)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s))≤(1:ℝ)*(1/4):=mul_le_mul_of_nonneg_left (bu _ e032t0).2 e032c0
  have e032lo:0≤((0:ℝ)+(1:ℝ)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s))):=by linarith only [e032l0]
  have e032hi:((0:ℝ)+(1:ℝ)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s)))≤(1:ℝ)/4:=by linarith only [sl,su,e032h0]
  unfold dirC
  rw [max_eq_left (show ((((24:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s)))≤(1:ℝ) from by linarith only [sl,su,e032hi])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e033 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirC) ((((-5:ℝ)/7)+((1:ℝ)/7)*s)+(1:ℝ)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s)))=((1:ℝ)):=by
  have e033c0:0≤(1:ℝ):=by linarith only [sl,su]
  have e033t0:0≤(((-5:ℝ)/7)+((1:ℝ)/7)*s):=by linarith only [sl,su]
  have e033l0:0≤(1:ℝ)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s)):=mul_nonneg e033c0 (bu _ e033t0).1
  have e033h0:(1:ℝ)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s))≤(1:ℝ)*(1/4):=mul_le_mul_of_nonneg_left (bu _ e033t0).2 e033c0
  have e033lo:0≤((0:ℝ)+(1:ℝ)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s))):=by linarith only [e033l0]
  have e033hi:((0:ℝ)+(1:ℝ)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s)))≤(1:ℝ)/4:=by linarith only [sl,su,e033h0]
  unfold dirC
  rw [max_eq_left (show ((((-5:ℝ)/7)+((1:ℝ)/7)*s)+(1:ℝ)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s)))≤(1:ℝ) from by linarith only [sl,su,e033hi])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e034 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirD u) ((((19:ℝ)/7)+((-1:ℝ)/7)*s))=((((19:ℝ)/7)+((-1:ℝ)/7)*s)+(1:ℝ)*(u (((19:ℝ)/7)+((-1:ℝ)/7)*s))):=by
  unfold dirD
  ring

theorem fourth_stage_e035 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirD u) ((((31:ℝ)/7)+((-2:ℝ)/7)*s))=((((31:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (((31:ℝ)/7)+((-2:ℝ)/7)*s))):=by
  unfold dirD
  ring

theorem fourth_stage_e036 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirD u) ((((-5:ℝ)/7)+((1:ℝ)/7)*s))=((((-5:ℝ)/7)+((1:ℝ)/7)*s)+(1:ℝ)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s))):=by
  unfold dirD
  ring

theorem fourth_stage_e037 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirD u) ((((557:ℝ)/77)+((-47:ℝ)/77)*s))=((((557:ℝ)/77)+((-47:ℝ)/77)*s)+(1:ℝ)*(u (((557:ℝ)/77)+((-47:ℝ)/77)*s))):=by
  unfold dirD
  ring

theorem fourth_stage_e038 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirD u) ((1:ℝ))=((1:ℝ)+(1:ℝ)*(u (1:ℝ))):=by
  unfold dirD
  ring

theorem fourth_stage_e039 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirD u) ((1:ℝ))=((1:ℝ)+(1:ℝ)*(u (1:ℝ))):=by
  unfold dirD
  ring


end
end OrderValue
