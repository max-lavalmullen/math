import MathProofs.OrderValueFourthDirectionBase
namespace OrderValue
noncomputable section
set_option maxHeartbeats 1500000
theorem fourth_stage_e072 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirD u) ((((19:ℝ)/7)+((-1:ℝ)/7)*s))=((((19:ℝ)/7)+((-1:ℝ)/7)*s)+(1:ℝ)*(u (((19:ℝ)/7)+((-1:ℝ)/7)*s))):=by
  unfold dirD
  ring

theorem fourth_stage_e073 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirB s) ((1:ℝ)+((1:ℝ)/2)*(u (1:ℝ)))=((((557:ℝ)/77)+((-47:ℝ)/77)*s)+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*(u (1:ℝ))):=by
  have e073c0:0≤((1:ℝ)/2):=by linarith only [sl,su]
  have e073t0:0≤(1:ℝ):=by linarith only [sl,su]
  have e073l0:0≤((1:ℝ)/2)*(u (1:ℝ)):=mul_nonneg e073c0 (bu _ e073t0).1
  have e073h0:((1:ℝ)/2)*(u (1:ℝ))≤((1:ℝ)/2)*(1/4):=mul_le_mul_of_nonneg_left (bu _ e073t0).2 e073c0
  have e073lo:0≤((0:ℝ)+((1:ℝ)/2)*(u (1:ℝ))):=by linarith only [e073l0]
  have e073hi:((0:ℝ)+((1:ℝ)/2)*(u (1:ℝ)))≤(1:ℝ)/4:=by linarith only [sl,su,e073h0]
  unfold dirB dirQ dirLow dirHigh
  rw [max_eq_right (show (((24:ℝ)/7)+((-2:ℝ)/7)*s)≤((1:ℝ)+((1:ℝ)/2)*(u (1:ℝ))) from by linarith only [sl,su,e073lo])]
  rw [max_eq_left (show ((1:ℝ)+((1:ℝ)/2)*(u (1:ℝ)))≤(((19:ℝ)/7)+((-1:ℝ)/7)*s) from by linarith only [sl,su,e073hi])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e074 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirC) ((((-5:ℝ)/7)+((1:ℝ)/7)*s)+((1:ℝ)/2)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s)))=((1:ℝ)):=by
  have e074c0:0≤((1:ℝ)/2):=by linarith only [sl,su]
  have e074t0:0≤(((-5:ℝ)/7)+((1:ℝ)/7)*s):=by linarith only [sl,su]
  have e074l0:0≤((1:ℝ)/2)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s)):=mul_nonneg e074c0 (bu _ e074t0).1
  have e074h0:((1:ℝ)/2)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s))≤((1:ℝ)/2)*(1/4):=mul_le_mul_of_nonneg_left (bu _ e074t0).2 e074c0
  have e074lo:0≤((0:ℝ)+((1:ℝ)/2)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s))):=by linarith only [e074l0]
  have e074hi:((0:ℝ)+((1:ℝ)/2)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s)))≤(1:ℝ)/4:=by linarith only [sl,su,e074h0]
  unfold dirC
  rw [max_eq_left (show ((((-5:ℝ)/7)+((1:ℝ)/7)*s)+((1:ℝ)/2)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s)))≤(1:ℝ) from by linarith only [sl,su,e074hi])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e075 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirD u) ((((317:ℝ)/77)+((-47:ℝ)/154)*s))=((((317:ℝ)/77)+((-47:ℝ)/154)*s)+(1:ℝ)*(u (((317:ℝ)/77)+((-47:ℝ)/154)*s))):=by
  unfold dirD
  ring

theorem fourth_stage_e076 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirA s) ((((317:ℝ)/77)+((-47:ℝ)/154)*s)+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*(u (1:ℝ))+((1:ℝ)/3)*(u (((317:ℝ)/77)+((-47:ℝ)/154)*s)))=((((83:ℝ)/11)+((-13:ℝ)/22)*s)+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*(u (1:ℝ))+((1:ℝ)/3)*(u (((317:ℝ)/77)+((-47:ℝ)/154)*s))):=by
  unfold dirA dirLow
  ring

theorem fourth_stage_e077 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirB s) ((((19:ℝ)/7)+((-1:ℝ)/7)*s)+((1:ℝ)/6)*(u (1:ℝ))+((1:ℝ)/3)*(u (((19:ℝ)/7)+((-1:ℝ)/7)*s)))=((((19:ℝ)/7)+((-1:ℝ)/7)*s)+((1:ℝ)/6)*(u (1:ℝ))+((1:ℝ)/3)*(u (((19:ℝ)/7)+((-1:ℝ)/7)*s))):=by
  have e077c0:0≤((1:ℝ)/6):=by linarith only [sl,su]
  have e077t0:0≤(1:ℝ):=by linarith only [sl,su]
  have e077l0:0≤((1:ℝ)/6)*(u (1:ℝ)):=mul_nonneg e077c0 (bu _ e077t0).1
  have e077h0:((1:ℝ)/6)*(u (1:ℝ))≤((1:ℝ)/6)*(1/4):=mul_le_mul_of_nonneg_left (bu _ e077t0).2 e077c0
  have e077c1:0≤((1:ℝ)/3):=by linarith only [sl,su]
  have e077t1:0≤(((19:ℝ)/7)+((-1:ℝ)/7)*s):=by linarith only [sl,su]
  have e077l1:0≤((1:ℝ)/3)*(u (((19:ℝ)/7)+((-1:ℝ)/7)*s)):=mul_nonneg e077c1 (bu _ e077t1).1
  have e077h1:((1:ℝ)/3)*(u (((19:ℝ)/7)+((-1:ℝ)/7)*s))≤((1:ℝ)/3)*(1/4):=mul_le_mul_of_nonneg_left (bu _ e077t1).2 e077c1
  have e077lo:0≤((0:ℝ)+((1:ℝ)/6)*(u (1:ℝ))+((1:ℝ)/3)*(u (((19:ℝ)/7)+((-1:ℝ)/7)*s))):=by linarith only [e077l0,e077l1]
  have e077hi:((0:ℝ)+((1:ℝ)/6)*(u (1:ℝ))+((1:ℝ)/3)*(u (((19:ℝ)/7)+((-1:ℝ)/7)*s)))≤(1:ℝ)/4:=by linarith only [sl,su,e077h0,e077h1]
  unfold dirB dirQ dirLow dirHigh
  rw [max_eq_right (show (((24:ℝ)/7)+((-2:ℝ)/7)*s)≤((((19:ℝ)/7)+((-1:ℝ)/7)*s)+((1:ℝ)/6)*(u (1:ℝ))+((1:ℝ)/3)*(u (((19:ℝ)/7)+((-1:ℝ)/7)*s))) from by linarith only [sl,su,e077lo])]
  rw [max_eq_right (show (((19:ℝ)/7)+((-1:ℝ)/7)*s)≤((((19:ℝ)/7)+((-1:ℝ)/7)*s)+((1:ℝ)/6)*(u (1:ℝ))+((1:ℝ)/3)*(u (((19:ℝ)/7)+((-1:ℝ)/7)*s))) from by linarith only [sl,su,e077lo])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e078 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirC) ((1:ℝ)+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*(u (0:ℝ))+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s))+((1:ℝ)/6)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s))+((1:ℝ)/3)*(u (1:ℝ)))=((1:ℝ)+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*(u (0:ℝ))+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s))+((1:ℝ)/6)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s))+((1:ℝ)/3)*(u (1:ℝ))):=by
  have e078c0:0≤(((-2:ℝ)/11)+((1:ℝ)/33)*s):=by linarith only [sl,su]
  have e078t0:0≤(0:ℝ):=by linarith only [sl,su]
  have e078l0:0≤(((-2:ℝ)/11)+((1:ℝ)/33)*s)*(u (0:ℝ)):=mul_nonneg e078c0 (bu _ e078t0).1
  have e078h0:(((-2:ℝ)/11)+((1:ℝ)/33)*s)*(u (0:ℝ))≤(((-2:ℝ)/11)+((1:ℝ)/33)*s)*(1/4):=mul_le_mul_of_nonneg_left (bu _ e078t0).2 e078c0
  have e078c1:0≤(((-2:ℝ)/11)+((1:ℝ)/33)*s):=by linarith only [sl,su]
  have e078t1:0≤(((24:ℝ)/7)+((-2:ℝ)/7)*s):=by linarith only [sl,su]
  have e078l1:0≤(((-2:ℝ)/11)+((1:ℝ)/33)*s)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s)):=mul_nonneg e078c1 (bu _ e078t1).1
  have e078h1:(((-2:ℝ)/11)+((1:ℝ)/33)*s)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s))≤(((-2:ℝ)/11)+((1:ℝ)/33)*s)*(1/4):=mul_le_mul_of_nonneg_left (bu _ e078t1).2 e078c1
  have e078c2:0≤((1:ℝ)/6):=by linarith only [sl,su]
  have e078t2:0≤(((-5:ℝ)/7)+((1:ℝ)/7)*s):=by linarith only [sl,su]
  have e078l2:0≤((1:ℝ)/6)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s)):=mul_nonneg e078c2 (bu _ e078t2).1
  have e078h2:((1:ℝ)/6)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s))≤((1:ℝ)/6)*(1/4):=mul_le_mul_of_nonneg_left (bu _ e078t2).2 e078c2
  have e078c3:0≤((1:ℝ)/3):=by linarith only [sl,su]
  have e078t3:0≤(1:ℝ):=by linarith only [sl,su]
  have e078l3:0≤((1:ℝ)/3)*(u (1:ℝ)):=mul_nonneg e078c3 (bu _ e078t3).1
  have e078h3:((1:ℝ)/3)*(u (1:ℝ))≤((1:ℝ)/3)*(1/4):=mul_le_mul_of_nonneg_left (bu _ e078t3).2 e078c3
  have e078lo:0≤((0:ℝ)+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*(u (0:ℝ))+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s))+((1:ℝ)/6)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s))+((1:ℝ)/3)*(u (1:ℝ))):=by linarith only [e078l0,e078l1,e078l2,e078l3]
  have e078hi:((0:ℝ)+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*(u (0:ℝ))+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s))+((1:ℝ)/6)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s))+((1:ℝ)/3)*(u (1:ℝ)))≤(1:ℝ)/4:=by linarith only [sl,su,e078h0,e078h1,e078h2,e078h3]
  unfold dirC
  rw [max_eq_right (show (1:ℝ)≤((1:ℝ)+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*(u (0:ℝ))+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s))+((1:ℝ)/6)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s))+((1:ℝ)/3)*(u (1:ℝ))) from by linarith only [sl,su,e078lo])]
  all_goals (ring_nf <;> try rw [hr] <;> ring)

theorem fourth_stage_e079 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    (dirD u) ((((289:ℝ)/77)+((-113:ℝ)/462)*s))=((((289:ℝ)/77)+((-113:ℝ)/462)*s)+(1:ℝ)*(u (((289:ℝ)/77)+((-113:ℝ)/462)*s))):=by
  unfold dirD
  ring


end
end OrderValue
