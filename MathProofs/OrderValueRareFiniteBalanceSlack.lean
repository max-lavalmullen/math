import MathProofs.OrderValueRareBalanceSlack
namespace OrderValue
noncomputable section

theorem rare_limit_finite_balance_slack {n : ℕ} (Y : Law n) {a : ℝ}
    (a0 : 0<a) (a1 : a≤1) (b1 : mu Y≤1)
    (inside : stop Y a≤1) (above : 1≤a+mu Y) :
    let H := hF (fun t=>t+a) (stop Y) (fun t=>max 1 t)
    let R := rF (fun t=>t+a) (stop Y) (fun t=>max 1 t)
    optRetain*R + balanceWeight (2*tailTent Y a/a)*optRetain*
      |a+mu Y+stop Y a-2|/12 ≤ H := by
  dsimp only
  let q := tailWeight Y
  let f := tailGain Y
  let d := tailTent Y a
  let b := mu Y
  let w := stop Y a
  let x := a+b
  let p := 2*d/a
  let u := |x+w-2|
  let H := hF (fun t=>t+a) (stop Y) (fun t=>max 1 t)
  let R := rF (fun t=>t+a) (stop Y) (fun t=>max 1 t)
  let D := 6*(R-H)
  change optRetain*R+balanceWeight p*optRetain*u/12≤H
  obtain ⟨q0,q1,d0,df,dq,qf,wf⟩ := tail_summary Y a a0.le a1
  change d≤f at df
  change d≤q*a/2 at dq
  change (1-q)*a+q+f≤w at wf
  have wa : w≤x := by simpa only [x,add_comm] using stop_le_mean_plus Y a a0.le
  have wb : b≤w := stop_ge_mu Y a
  have b0 : stop Y 0=b := stop_zero_eq Y
  have hb : b≤1 := b1
  have p0 : 0≤p := div_nonneg (by linarith only [d0]) a0.le
  have pq : p≤q := (div_le_iff₀ a0).mpr (by linarith only [dq])
  have pa : p*a=2*d := div_mul_cancel₀ _ a0.ne'
  have Yj : stop Y 1+stop Y (1+a)-2*stop Y ((1+(1+a))/2)=d :=
    shoulder_mixture_tent Y a0.le
  have Zj := peak_jensen (c:=1) (x:=x) (y:=w) wa
  change w≤1 at inside
  change 1≤x at above
  rw [max_eq_right (sub_nonneg.mpr above),max_eq_right (sub_nonneg.mpr inside)] at Zj
  have Fy : stop Y 1=1+f := stop_one_tail Y
  have G := stop_ge_level Y ((1+(1+a))/2)
  have Z := le_max_left (1:ℝ) ((x+w)/2)
  have HH : peakBase a p≤3*H := by
    unfold H hF avgF pairF peakBase
    simp only [zero_add,max_eq_left (zero_le_one : (0:ℝ)≤1),b0,max_eq_left a1,max_eq_left hb,Fy]
    rw [show b+a=x by dsimp [x]; ring]
    dsimp [w] at Z
    nlinarith only [Z,G,df,pa]
  have DD : D=d+min (x-1) (1-w) := by
    unfold D H R hF rF avgF pairF
    simp only [zero_add,max_eq_left (zero_le_one : (0:ℝ)≤1),b0,max_eq_left a1,max_eq_left hb]
    rw [show b+a=x by dsimp [x]; ring]
    dsimp [w] at Zj
    linarith only [Yj,Zj]
  have exactMin : 2*min (x-1) (1-w)=x-w-u := by
    by_cases j : x+w≤2
    · rw [min_eq_left (by linarith only [j]),show u= -(x+w-2) from abs_of_nonpos (by linarith only [j])]
      ring
    · have j' : 2≤x+w := le_of_lt (lt_of_not_ge j)
      rw [min_eq_right (by linarith only [j']),show u=x+w-2 from abs_of_nonneg (sub_nonneg.mpr j')]
      ring
  have D1 : D≤a*(1+p)/2-u/2 := by
    rw [DD]
    dsimp [x] at exactMin
    nlinarith only [exactMin,wb,pa]
  have D2 : D≤(1-p)*(1-a) := by
    rw [DD]
    have m := min_le_right (x-1) (1-w)
    have t := mul_le_mul_of_nonneg_right (sub_le_sub_left pq 1) (sub_nonneg.mpr a1)
    nlinarith only [m,t,wf,df]
  have A := peak_base_balance_slack p0 (pq.trans q1) D1 D2
  have K := mul_le_mul_of_nonneg_left HH (show 0≤2*(1-optRetain) by
    linarith only [opt_retention_bounds.2])
  dsimp [D] at A
  nlinarith only [A,K]

#print axioms rare_limit_finite_balance_slack
end
end OrderValue
