import MathProofs.OrderValueRareShiftIdentity
import MathProofs.OrderValueLimit

namespace OrderValue
noncomputable section

/-- Stop-value formulas on the shifted balance plane, with explicit cutpoint hypotheses. -/
theorem shifted_stop_formula {a q b e : ℝ}
    (a0 : 0≤a) (a1 : a≤1) (q0 : 0≤q) (q1 : q≤1)
    (el : 0<e) (eu : e≤1) (hs : 2*e≤a)
    (b0 : 0≤b) (b1 : b≤1)
    (bm : (1-q)*a+q*(1+(a-e)/2)=b)
    (balance : a+(2-e)*b=2) :
    let X := rare a e a0 el eu
    let Y := two q a (1+(a-e)/2) q0 q1 a0 (by linarith)
    let v := 1+q*(a-e)/4
    let h := (a+(1-e)*v+(1+(a-e)/2)+1)/3
    hF (stop X) (stop Y) (fun t=>max 1 t)=h ∧
    rF (stop X) (stop Y) (fun t=>max 1 t)=h+(q*(a-e)/2+1-b)/6 := by
  dsimp only
  let c := 1+(a-e)/2
  let X := rare a e a0 el eu
  let Y := two q a c q0 q1 a0 (by dsimp [c]; linarith)
  let Z := fun t : ℝ=>max 1 t
  let v := 1+q*(a-e)/4
  let h := (a+(1-e)*v+c+1)/3
  change hF (stop X) (stop Y) Z=h ∧ rF (stop X) (stop Y) Z=h+(q*(a-e)/2+1-b)/6
  have c1 : 1≤c := by dsimp [c]; linarith
  have ac : a≤c := a1.trans c1
  have Xlin (t : ℝ) (t0 : 0≤t) (t2 : t≤2) : stop X t=a+(1-e)*t := by
    change stop (two e 0 (a/e) el.le eu le_rfl (div_nonneg a0 el.le)) t=_
    rw [(two_calc e 0 (a/e) t el.le eu le_rfl (div_nonneg a0 el.le)).2,
      max_eq_right t0,max_eq_left (t2.trans ((le_div_iff₀ el).mpr hs)),mul_div_cancel₀ _ el.ne']
    ring
  have Yformula (t : ℝ) : stop Y t=(1-q)*max a t+q*max c t :=
    (two_calc q a c t q0 q1 a0 (a0.trans ac)).2
  have Y0 : stop Y 0=b := by
    rw [Yformula,max_eq_left a0,max_eq_left (a0.trans ac)]
    exact bm
  have Ya : stop Y a=b := by
    rw [Yformula,max_self,max_eq_left ac]
    exact bm
  have Yc : stop Y c=c := by rw [Yformula,max_eq_right ac,max_self]; ring
  have Y1 : stop Y 1=1+q*(a-e)/2 := by
    rw [Yformula,max_eq_right a1,max_eq_left c1]
    dsimp [c]; ring
  have gc : c≤1+a-e := by dsimp [c]; linarith
  have Yt : stop Y (1+a-e)=1+a-e := by
    rw [Yformula,max_eq_right (ac.trans gc),max_eq_right gc]; ring
  have X0 : stop X 0=a := by rw [Xlin _ le_rfl (by norm_num),mul_zero,add_zero]
  have X1 : stop X 1=1+a-e := by rw [Xlin _ (by norm_num) (by norm_num)]; ring
  have Xb : stop X b=2-b := by
    rw [Xlin _ b0 (by linarith only [b1])]; nlinarith only [balance]
  have z0 : Z 0=1 := max_eq_left (by norm_num)
  have z1 : Z 1=1 := max_self _
  have za : Z a=1 := max_eq_left a1
  have zb : Z b=1 := max_eq_left b1
  have zx : Z (2-b)=2-b := max_eq_right (by linarith only [b1])
  have vy : 0≤q*(a-e) := mul_nonneg q0 (by linarith)
  have vz : q*(a-e)≤1 := by
    have m := mul_le_mul_of_nonneg_right q1 (show 0≤a-e by linarith)
    linarith only [m,a1,el]
  have xv : stop X v=a+(1-e)*v := Xlin v (by dsimp [v]; linarith) (by dsimp [v]; linarith)
  have rx : stop X (stop Y 1)+stop X 1 = 2*(a+(1-e)*v) := by
    rw [Xlin _ (by rw [Y1]; linarith) (by rw [Y1]; linarith),Xlin _ (by norm_num) (by norm_num),Y1]
    dsimp [v]; ring
  constructor
  · unfold hF avgF pairF
    rw [z0,Y0,X0,zb,za,X1,Ya,Xb,Y1,
      show (1+q*(a-e)/2+1)/2=v by dsimp [v]; ring,
      show (1+(1+a-e))/2=c by dsimp [c]; ring,
      show (2-b+b)/2=1 by ring,xv,Yc,z1]
  · unfold rF pairF
    rw [z0,Y0,X0,zb,za,Xb,Ya,zb,zx,X1,Yt]
    have rx' : stop X (stop Y 1)+(1+a-e)=2*(a+(1-e)*v) := by rw [←X1]; exact rx
    dsimp [h,c]
    rw [Y1] at rx' ⊢
    linarith only [rx']
 
#print axioms shifted_stop_formula
end
end OrderValue
