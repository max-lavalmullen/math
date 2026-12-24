import MathProofs.OrderValueMovingBase
namespace OrderValue
noncomputable section

def shoulderStar:ℝ:=jLo (Real.sqrt 102)

theorem shoulder_star_band : (53:ℝ)/100≤shoulderStar ∧ shoulderStar≤56/100:=by
  obtain ⟨_,sl,su⟩:=base_sqrt_bounds
  unfold shoulderStar jLo
  constructor <;> linarith

theorem moving_weight_star : movingQ shoulderStar=jQ (Real.sqrt 102):=by
  let s:=Real.sqrt (102:ℝ)
  obtain ⟨hr,sl,su⟩:=base_sqrt_bounds
  change movingQ (jLo s)=jQ s
  change s^2=102 at hr
  change (10099504938:ℝ)/10^9≤s at sl
  change s≤(10099504939:ℝ)/10^9 at su
  unfold movingQ jLo jQ
  apply (div_eq_iff (show 1-((24:ℝ)/7+(-2:ℝ)/7*s)/2≠0 by linarith)).mpr
  ring_nf
  rw [hr]
  <;> ring

theorem moving_hi_star : movingHi shoulderStar=jHi (Real.sqrt 102):=by unfold movingHi shoulderStar jHi jLo;ring

theorem moving_base_at_star : movingA shoulderStar=baseA (Real.sqrt 102) ∧ movingB shoulderStar=baseB (Real.sqrt 102):=by
  refine ⟨rfl,?_⟩
  funext t
  unfold movingB baseB
  rw [moving_weight_star,moving_hi_star]
  rfl

theorem moving_base_exact_gap (a:ℝ)(al:53/100≤a)(au:a≤56/100):
    h4F (movingA a) (movingB a) baseC baseD-jointRho*r4F (movingA a) (movingB a) baseC baseD
      =((13*jointRho-9)/12)*(a-shoulderStar)^2/(2-a):=by
  obtain ⟨_,_,_,_,H,R⟩:=moving_panel_table a al au
  rw [H,R]
  let s:=Real.sqrt (102:ℝ)
  have ss:s^2=102:=Real.sq_sqrt (by norm_num)
  have s3:s^3=102*s:=by
    calc
      s^3=s^2*s:=by ring
      _=102*s:=by rw [ss]
  change (9*a^2-2*a-24)/(12*a-24)-((267+4*s)/321)*((13*a^2-6*a-24)/(12*a-24))=
    ((13*((267+4*s)/321)-9)/12)*(a-jLo s)^2/(2-a)
  unfold jLo
  have K:12*a-24= -(12*(2-a)):=by ring
  rw [K]
  field_simp [show 2-a≠0 by linarith]
  ring_nf
  rw [ss,s3]
  <;> ring

theorem moving_base_gap_nonneg (a:ℝ)(al:53/100≤a)(au:a≤56/100):
    0≤h4F (movingA a) (movingB a) baseC baseD-jointRho*r4F (movingA a) (movingB a) baseC baseD:=by
  rw [moving_base_exact_gap a al au]
  have s0:=Real.sqrt_nonneg (102:ℝ)
  have p:0≤(13*jointRho-9)/12:=by unfold jointRho;linarith
  exact div_nonneg (mul_nonneg p (sq_nonneg _)) (by linarith)

theorem moving_star_values :
    h4F (movingA shoulderStar) (movingB shoulderStar) baseC baseD=jointRho*jointR0 ∧
    r4F (movingA shoulderStar) (movingB shoulderStar) baseC baseD=jointR0:=by
  obtain ⟨al,au⟩:=shoulder_star_band
  have G:=moving_base_exact_gap shoulderStar al au
  simp only [sub_self,pow_two,mul_zero,zero_div,sub_eq_zero] at G
  obtain ⟨_,_,_,_,_,R⟩:=moving_panel_table shoulderStar al au
  have E:r4F (movingA shoulderStar) (movingB shoulderStar) baseC baseD=jointR0:=by
    rw [R]
    let s:=Real.sqrt (102:ℝ)
    have ss:s^2=102:=Real.sq_sqrt (by norm_num)
    change (13*(jLo s)^2-6*jLo s-24)/(12*jLo s-24)=391/77-57/154*s
    have ne:12*jLo s-24≠0:=by change 12*shoulderStar-24≠0;linarith
    apply (div_eq_iff ne).mpr
    unfold jLo
    ring_nf
    rw [ss]
    <;> ring
  exact ⟨G.trans (congrArg (fun x=>jointRho*x) E),E⟩

#print axioms moving_weight_star
#print axioms moving_base_exact_gap
#print axioms moving_star_values
end
end OrderValue
