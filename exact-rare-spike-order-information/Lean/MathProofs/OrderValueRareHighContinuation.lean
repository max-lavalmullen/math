import MathProofs.OrderValueShoulderIntegrable
namespace OrderValue
open MeasureTheory
noncomputable section

theorem rare_limit_high_finite {n : ℕ} (Y : Law n) {a : ℝ}
    (a0 : 0≤a) (a1 : a≤1) (b1 : mu Y≤1) (high : 1≤stop Y a) :
    (27/28 : ℝ)*rF (fun t=>t+a) (stop Y) (fun t=>max 1 t) ≤
      hF (fun t=>t+a) (stop Y) (fun t=>max 1 t) := by
  let q := tailWeight Y
  let f := tailGain Y
  let d := tailTent Y a
  let b := mu Y
  let w := stop Y a
  have hb : b≤1 := b1
  obtain ⟨q0,q1,d0,df,dq,qf,_⟩ := tail_summary Y a a0 a1
  have ba : w≤a+b := by simpa only [add_comm] using stop_le_mean_plus Y a a0
  have b0 : stop Y 0=b := stop_zero_eq Y
  have dB : q+d≤b := by change q+f≤b at qf; change d≤f at df; linarith only [qf,df]
  have Yj : stop Y 1+stop Y (1+a)-2*stop Y ((1+(1+a))/2)=d :=
    shoulder_mixture_tent Y a0
  have Zj := peak_jensen (c:=1) ba
  have hw : 1≤w := high
  rw [max_eq_left (sub_nonpos.mpr hw),min_eq_right (le_max_left _ _)] at Zj
  have Fy : stop Y 1=1+f := stop_one_tail Y
  have G := stop_ge_level Y ((1+(1+a))/2)
  have Z := le_max_left (1:ℝ) ((a+b+w)/2)
  have H : 3+3*a/2≤3*hF (fun t=>t+a) (stop Y) (fun t=>max 1 t) := by
    unfold hF avgF pairF
    simp only [zero_add,max_eq_left (zero_le_one : (0:ℝ)≤1),b0,max_eq_left a1,max_eq_left hb,Fy]
    rw [show b+a=a+b by ring]
    have f0 : 0≤f := d0.trans df
    dsimp [w] at Z
    linarith only [Z,G,f0]
  have D : 6*(rF (fun t=>t+a) (stop Y) (fun t=>max 1 t) -
      hF (fun t=>t+a) (stop Y) (fun t=>max 1 t))=d := by
    unfold hF rF avgF pairF
    simp only [zero_add,max_eq_left (zero_le_one : (0:ℝ)≤1),b0,max_eq_left a1,max_eq_left hb]
    rw [show b+a=a+b by ring]
    dsimp [w] at Zj
    linarith only [Yj,Zj]
  have dA : d*(2+a)≤a := by
    have U := mul_le_mul_of_nonneg_right (dB.trans hb) a0
    change d≤q*a/2 at dq
    nlinarith only [U,dq]
  have P : 27*a≤(2+a)*(6+3*a) := by
    have T := mul_nonneg (sub_nonneg.mpr a1) (show 0≤4-a by linarith only [a1])
    nlinarith only [T]
  have dd : 27*d≤6+3*a := by
    apply le_of_mul_le_mul_right _ (show 0<2+a by linarith only [a0])
    nlinarith only [P,mul_le_mul_of_nonneg_left dA (show (0:ℝ)≤27 by norm_num)]
  linarith only [H,D,dd]

theorem rare_limit_high_integrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (hy : Measurable Y)
    (iy : Integrable Y P) (pos : ∀ ω, 0≤Y ω) (b1 : integralStage P Y 0≤1)
    {a : ℝ} (a0 : 0≤a) (a1 : a≤1) (high : 1 < integralStage P Y a) :
    (27/28 : ℝ)*rF (fun t=>t+a) (integralStage P Y) (fun t=>max 1 t) ≤
      hF (fun t=>t+a) (integralStage P Y) (fun t=>max 1 t) := by
  let F := fun t : ℝ => t+a
  let G := integralStage P Y
  let Z := fun t : ℝ => max 1 t
  change (27/28 : ℝ)*rF F G Z ≤ hF F G Z
  have hF0 : stageLE F F 0 := by intro s t d _ h; dsimp [F]; linarith only [h]
  have hZ0 : stageLE Z Z 0 := by
    intro s t d hd h
    have v := le_max_left (1:ℝ) t
    have w := le_max_right (1:ℝ) t
    dsimp [Z]
    exact max_le (by linarith only [hd,v]) (by linarith only [h,w])
  by_contra! goal
  let gap := (27/28 : ℝ)*rF F G Z-hF F G Z
  have gap0 : 0<gap := sub_pos.mpr goal
  let e := min gap (G a-1)/4
  have e0 : 0<e := div_pos (lt_min gap0 (sub_pos.mpr high)) (by norm_num)
  have ea : 4*e≤G a-1 := by dsimp [e]; linarith only [min_le_right gap (G a-1)]
  have eg : 4*e≤gap := by dsimp [e]; linarith only [min_le_left gap (G a-1)]
  obtain ⟨n,X,gx,xg⟩ := integral_stage_approx P Y hy iy pos e0
  have m := xg 0 0 0 le_rfl (by simp)
  rw [stop_zero_eq,add_zero,add_comm] at m
  have mx : mu X≤1+e := by linarith only [m,b1]
  obtain ⟨S,mS,cap⟩ := cap_mean_uniform X e0.le mx
  have gS : stageLE G (stop S) (2*e) := by
    intro s t d d0 hh
    have A := gx s t d d0 hh
    have B := (cap t).2
    linarith only [A,B]
  have Sg : stageLE (stop S) G e := by
    intro s t d d0 hh
    exact (cap s).1.trans (xg s t d d0 hh)
  have ga := gS a a 0 le_rfl (by simp)
  have hs : 1≤stop S a := by linarith only [ga,ea,e0]
  have R := rF_le (by norm_num) (by linarith only [e0] : 0≤2*e)
    (by norm_num) hF0 gS hZ0
  have H := hF_le (by norm_num) e0.le (by norm_num) hF0 Sg hZ0
  have U := mul_le_mul_of_nonneg_left R (show (0:ℝ)≤27/28 by norm_num)
  have L := rare_limit_high_finite S a0 a1 mS hs
  change (27/28 : ℝ)*rF F (stop S) Z≤hF F (stop S) Z at L
  dsimp [gap] at eg
  linarith only [U,H,L,eg,e0]

#print axioms rare_limit_high_finite
#print axioms rare_limit_high_integrable
end
end OrderValue
