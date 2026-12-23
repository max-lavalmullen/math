import MathProofs.OrderValueRareLowGap
namespace OrderValue
noncomputable section

theorem rare_limit_low_finite {n : ℕ} (Y : Law n) {a : ℝ}
    (a0 : 0≤a) (a1 : a≤1) (low : a+mu Y≤1) :
    (48/49 : ℝ)*rF (fun t=>t+a) (stop Y) (fun t=>max 1 t) ≤
      hF (fun t=>t+a) (stop Y) (fun t=>max 1 t) := by
  let q := tailWeight Y
  let f := tailGain Y
  let d := tailTent Y a
  let b := mu Y
  let w := stop Y a
  have hb : b≤1 := by change a+b≤1 at low; linarith only [a0,low]
  obtain ⟨q0,q1,d0,df,dq,qf,_⟩ := tail_summary Y a a0 a1
  have ba : w≤a+b := by simpa only [add_comm] using stop_le_mean_plus Y a a0
  have b0 : stop Y 0=b := stop_zero_eq Y
  have dB : q+d≤b := by change q+f≤b at qf; change d≤f at df; linarith only [qf,df]
  have Yj : stop Y 1+stop Y (1+a)-2*stop Y ((1+(1+a))/2)=d :=
    shoulder_mixture_tent Y a0
  have Zj := peak_jensen (c:=1) ba
  rw [max_eq_left (sub_nonpos.mpr low),min_eq_left (le_max_left _ _)] at Zj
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
  exact rare_low_affine_scalar_gap a0 low dq dB (by linarith only [H,a0]) D.symm

#print axioms rare_limit_low_finite
end
end OrderValue
