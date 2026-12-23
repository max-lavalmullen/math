import MathProofs.OrderValueFourthDirectionLaw
namespace OrderValue
open MeasureTheory Filter Set
noncomputable section
set_option maxHeartbeats 1500000

theorem fourth_direction_revealed_bound (s:ℝ)(hr:s^2=102)
    (sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4)
    (au:∀ t v:ℝ,0≤t→t≤v→u v≤u t):
    (391:ℝ)/77-(57:ℝ)/154*s≤r4F (dirA s) (dirB s) dirC (dirD u) ∧
    r4F (dirA s) (dirB s) dirC (dirD u)≤
      (391:ℝ)/77-(57:ℝ)/154*s+((27+s)/66)*u 0 :=by
  obtain ⟨_,R⟩:=fourth_direction_exact s hr sl su u bu
  rw [R]
  have h0:0≤(((-5:ℝ)/7)+((1:ℝ)/7)*s):=by linarith only [sl,su]
  have h1:0≤(1:ℝ):=by norm_num
  have h2:0≤(((557:ℝ)/77)+((-47:ℝ)/77)*s):=by linarith only [sl,su]
  have h3:0≤(((19:ℝ)/7)+((-1:ℝ)/7)*s):=by linarith only [sl,su]
  have h4:0≤(((31:ℝ)/7)+((-2:ℝ)/7)*s):=by linarith only [sl,su]
  have h5:0≤(((821:ℝ)/77)+((-69:ℝ)/77)*s):=by linarith only [sl,su]
  have c1:0≤(((3:ℝ)/88)+((1:ℝ)/66)*s):=by linarith only [sl,su]
  have p0:0≤u _ :=(bu _ h0).1
  have p1:0≤u (1:ℝ):=(bu _ h1).1
  have p2:0≤u _ :=(bu _ h2).1
  have p3:0≤u _ :=(bu _ h3).1
  have p4:0≤u _ :=(bu _ h4).1
  have p5:0≤u _ :=(bu _ h5).1
  have q1:=mul_nonneg c1 p1
  have z0:=mul_le_mul_of_nonneg_left (au 0 _ (by norm_num) h0) (show (0:ℝ)≤1/24 by norm_num)
  have z1:=mul_le_mul_of_nonneg_left (au 0 _ (by norm_num) h1) c1
  have z2:=mul_le_mul_of_nonneg_left (au 0 _ (by norm_num) h2) (show (0:ℝ)≤1/12 by norm_num)
  have z3:=mul_le_mul_of_nonneg_left (au 0 _ (by norm_num) h3) (show (0:ℝ)≤1/12 by norm_num)
  have z4:=mul_le_mul_of_nonneg_left (au 0 _ (by norm_num) h4) (show (0:ℝ)≤1/8 by norm_num)
  have z5:=mul_le_mul_of_nonneg_left (au 0 _ (by norm_num) h5) (show (0:ℝ)≤1/24 by norm_num)
  constructor
  · linarith only [p0,q1,p2,p3,p4,p5]
  · linarith only [z0,z1,z2,z3,z4,z5]

theorem fourth_law_ratio_quantitative {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (X:Ω→ℝ)(ix:Integrable X P)(nx:∀ᵐ x ∂P,0≤X x)
    (hmean:(∫ x,X x ∂P)≤1/4):
    let s:=Real.sqrt (102:ℝ)
    let m:=∫ x,X x ∂P
    let R0:ℝ:=391/77-57/154*s
    let R:=r4F (dirA s) (dirB s) dirC (integralStage P X)
    let H:=h4F (dirA s) (dirB s) dirC (integralStage P X)
    0<R ∧ R≤R0+(27+s)/66*m ∧
    (267+4*s)/321 + ((s-6)/132*m)/(R0+(27+s)/66*m) ≤ H/R :=by
  dsimp only
  let s:=Real.sqrt (102:ℝ)
  let m:=∫ x,X x ∂P
  let R0:ℝ:=391/77-57/154*s
  let R:=r4F (dirA s) (dirB s) dirC (integralStage P X)
  let H:=h4F (dirA s) (dirB s) dirC (integralStage P X)
  change 0<R ∧ R≤R0+(27+s)/66*m ∧ _≤H/R
  have hr:s^2=102:=Real.sq_sqrt (by norm_num)
  have s0:0≤s:=Real.sqrt_nonneg _
  have sl:(10099504938:ℝ)/10^9≤s:=by
    by_contra! h
    nlinarith only [hr,s0,h,mul_nonneg s0 (show 0≤(10099504938:ℝ)/10^9-s by linarith)]
  have su:s≤(10099504939:ℝ)/10^9:=by
    by_contra! h
    nlinarith only [hr,s0,h,mul_nonneg s0 (show 0≤s-(10099504939:ℝ)/10^9 by linarith)]
  let u:=fourthExcess P X
  have U:Antitone u:=fourth_excess_antitone P X ix
  have Z:u 0=m:=fourth_excess_mean P X nx
  have B:∀ t,0≤t→0≤u t ∧ u t≤1/4:=by
    intro t ht
    exact ⟨fourth_excess_nonneg P X t,(U ht).trans (Z.symm ▸ hmean)⟩
  have E:integralStage P X=dirD u:=by
    funext t
    exact fourth_excess_stage P X ix t
  obtain ⟨RL,RU⟩:=fourth_direction_revealed_bound s hr sl su u B (fun t v _ h=>U h)
  rw [←E] at RL RU
  rw [Z] at RU
  change R0≤R at RL
  change R≤R0+(27+s)/66*m at RU
  have Rp:0<R:=lt_of_lt_of_le (show 0<R0 by unfold R0; linarith only [sl,su]) RL
  have Mp:0≤m:=by rw [←Z]; exact fourth_excess_nonneg P X 0
  have C:0≤(s-6)/132:=by linarith only [sl,su]
  have N:0≤(s-6)/132*m:=mul_nonneg C Mp
  have G:=fourth_law_gap P X ix nx hmean
  change H-(267+4*s)/321*R≥(s-6)/132*m at G
  have Q:((s-6)/132*m)/(R0+(27+s)/66*m)≤((s-6)/132*m)/R:=
    div_le_div_of_nonneg_left N Rp RU
  have W:(267+4*s)/321+((s-6)/132*m)/R≤H/R:=by
    rw [←mul_div_cancel_right₀ ((267+4*s)/321) (ne_of_gt Rp),←add_div]
    exact (div_le_div_iff_of_pos_right Rp).mpr (by linarith only [G])
  exact ⟨Rp,RU,(add_le_add_left Q _).trans W⟩

#print axioms fourth_direction_revealed_bound
#print axioms fourth_law_ratio_quantitative
end
end OrderValue
