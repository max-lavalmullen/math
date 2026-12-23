import MathProofs.OrderValueFourthDirectionBase
namespace OrderValue
noncomputable section
set_option maxHeartbeats 1500000
theorem fourth_stage_e056 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirC) ((((19:ℝ)/7)+((-1:ℝ)/7)*s)+(1:ℝ)*(u (((19:ℝ)/7)+((-1:ℝ)/7)*s)))=((((19:ℝ)/7)+((-1:ℝ)/7)*s)+(1:ℝ)*(u (((19:ℝ)/7)+((-1:ℝ)/7)*s))):=by
  have e056c0:0≤(1:ℝ):=by linarith only [sl,su]
  have e056t0:0≤(((19:ℝ)/7)+((-1:ℝ)/7)*s):=by linarith only [sl,su]
  have e056l0:0≤(1:ℝ)*(u (((19:ℝ)/7)+((-1:ℝ)/7)*s)):=mul_nonneg e056c0 (bu _ e056t0).1
  have e056h0:(1:ℝ)*(u (((19:ℝ)/7)+((-1:ℝ)/7)*s))≤(1:ℝ)*(1/4):=mul_le_mul_of_nonneg_left (bu _ e056t0).2 e056c0
  have e056lo:0≤((0:ℝ)+(1:ℝ)*(u (((19:ℝ)/7)+((-1:ℝ)/7)*s))):=by linarith only [e056l0]
  have e056hi:((0:ℝ)+(1:ℝ)*(u (((19:ℝ)/7)+((-1:ℝ)/7)*s)))≤(1:ℝ)/4:=by linarith only [sl,su,e056h0]
  unfold dirC
  rw [max_eq_right (show (1:ℝ)≤((((19:ℝ)/7)+((-1:ℝ)/7)*s)+(1:ℝ)*(u (((19:ℝ)/7)+((-1:ℝ)/7)*s))) from by linarith only [sl,su,e056lo])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e057 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirC) ((((-5:ℝ)/7)+((1:ℝ)/7)*s)+(1:ℝ)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s)))=((1:ℝ)):=by
  have e057c0:0≤(1:ℝ):=by linarith only [sl,su]
  have e057t0:0≤(((-5:ℝ)/7)+((1:ℝ)/7)*s):=by linarith only [sl,su]
  have e057l0:0≤(1:ℝ)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s)):=mul_nonneg e057c0 (bu _ e057t0).1
  have e057h0:(1:ℝ)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s))≤(1:ℝ)*(1/4):=mul_le_mul_of_nonneg_left (bu _ e057t0).2 e057c0
  have e057lo:0≤((0:ℝ)+(1:ℝ)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s))):=by linarith only [e057l0]
  have e057hi:((0:ℝ)+(1:ℝ)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s)))≤(1:ℝ)/4:=by linarith only [sl,su,e057h0]
  unfold dirC
  rw [max_eq_left (show ((((-5:ℝ)/7)+((1:ℝ)/7)*s)+(1:ℝ)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s)))≤(1:ℝ) from by linarith only [sl,su,e057hi])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e058 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirD u) ((((821:ℝ)/77)+((-69:ℝ)/77)*s))=((((821:ℝ)/77)+((-69:ℝ)/77)*s)+(1:ℝ)*(u (((821:ℝ)/77)+((-69:ℝ)/77)*s))):=by
  unfold dirD
  ring

theorem fourth_stage_e059 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirD u) ((((31:ℝ)/7)+((-2:ℝ)/7)*s))=((((31:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (((31:ℝ)/7)+((-2:ℝ)/7)*s))):=by
  unfold dirD
  ring

theorem fourth_stage_e060 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirD u) ((((31:ℝ)/7)+((-2:ℝ)/7)*s))=((((31:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (((31:ℝ)/7)+((-2:ℝ)/7)*s))):=by
  unfold dirD
  ring

theorem fourth_stage_e061 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirD u) ((((557:ℝ)/77)+((-47:ℝ)/77)*s))=((((557:ℝ)/77)+((-47:ℝ)/77)*s)+(1:ℝ)*(u (((557:ℝ)/77)+((-47:ℝ)/77)*s))):=by
  unfold dirD
  ring

theorem fourth_stage_e062 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirD u) ((((19:ℝ)/7)+((-1:ℝ)/7)*s))=((((19:ℝ)/7)+((-1:ℝ)/7)*s)+(1:ℝ)*(u (((19:ℝ)/7)+((-1:ℝ)/7)*s))):=by
  unfold dirD
  ring

theorem fourth_stage_e063 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirD u) ((1:ℝ))=((1:ℝ)+(1:ℝ)*(u (1:ℝ))):=by
  unfold dirD
  ring


end
end OrderValue
