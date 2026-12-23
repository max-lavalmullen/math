import MathProofs.OrderValueRareFiniteEnvelope
import MathProofs.OrderValueRareFiniteCentral

namespace OrderValue
noncomputable section

def finiteSpikeTentWeight {n : ℕ} (Y : Law n) (a e : ℝ) : ℝ :=
  2*tailTent Y (a-e)/(a-e)

/-- The finite tent envelope applies to the actual stopped values when the sure
offer sits between the two final continuations. -/
theorem rare_actual_finite_envelope {n : ℕ} (Y : Law n) {a e : ℝ}
    (a0 : 0≤a) (a1 : a≤1) (e0 : 0<e) (e1 : e≤1)
    (hs : 2*e≤a) (b1 : mu Y≤1) (w1 : stop Y a≤1)
    (xb : 1≤a+(1-e)*mu Y) :
    let F := stop (rare a e a0 e0 e1)
    let G := stop Y
    let Z := fun t : ℝ=>max 1 t
    let H := hF F G Z
    let R := rF F G Z
    let p := finiteSpikeTentWeight Y a e
    finitePeakBase a p e≤3*H ∧
      6*(R-H)≤finitePeakLeft a p e ∧ 6*(R-H)≤finitePeakRight a p := by
  dsimp only
  let X := rare a e a0 e0 e1
  let F := stop X
  let G := stop Y
  let Z := fun t : ℝ=>max 1 t
  let b := mu Y
  let w := G a
  let x := a+(1-e)*b
  let f := tailGain Y
  let c := 1+(a-e)/2
  let q := tailWeight Y
  let d := tailTent Y (a-e)
  let p := finiteSpikeTentWeight Y a e
  have ae : 0<a-e := by linarith only [hs,e0]
  have ae1 : a-e≤1 := by linarith only [a1,e0]
  obtain ⟨q0,q1,d0,df,dq,_,_⟩ := tail_summary Y (a-e) ae.le ae1
  obtain ⟨_,_,_,_,_,_,wf⟩ := tail_summary Y a a0 a1
  have dp : d=p*(a-e)/2 := by
    have T : p*(a-e)=2*d := div_mul_cancel₀ _ ae.ne'
    linarith only [T]
  have pq : p≤q := (div_le_iff₀ ae).mpr (by linarith only [dq])
  have G0 : G 0=b := stop_zero_eq Y
  have b0 : 0≤b := by rw [←G0]; exact stop_ge_level Y 0
  have wb : b≤w := stop_ge_mu Y a
  have G1 : G 1=1+f := stop_one_tail Y
  have gu : G 1≤2 := by
    have T := stop_le_mean_plus Y 1 (by norm_num)
    linarith only [T,b1]
  have gl : 1≤G 1 := stop_ge_level Y 1
  have Flin (t : ℝ) (t0 : 0≤t) (t2 : t≤2) : F t=a+(1-e)*t := by
    change stop (two e 0 (a/e) e0.le e1 le_rfl (div_nonneg a0 e0.le)) t=_
    rw [(two_calc e 0 (a/e) t e0.le e1 le_rfl (div_nonneg a0 e0.le)).2,
      max_eq_right t0,max_eq_left (t2.trans ((le_div_iff₀ e0).mpr hs)),mul_div_cancel₀ _ e0.ne']
    ring
  have F0 : F 0=a := by rw [Flin _ le_rfl (by norm_num),mul_zero,add_zero]
  have F1 : F 1=1+a-e := by rw [Flin _ (by norm_num) (by norm_num)]; ring
  have Fb : F b=x := Flin b b0 (by linarith only [b1])
  have z0 : Z 0=1 := max_eq_left (by norm_num)
  have za : Z a=1 := max_eq_left a1
  have zb : Z b=1 := max_eq_left b1
  let v := (G 1+1)/2
  have Fv : F v=a+(1-e)*v := Flin v (by dsimp [v]; linarith only [gl]) (by dsimp [v]; linarith only [gu])
  have Fg : F (G 1)+F 1=2*(a+(1-e)*v) := by
    rw [Flin _ (by linarith only [gl]) gu,Flin 1 (by norm_num) (by norm_num)]
    dsimp [v]; ring
  have HH : 3*hF F G Z=a+(1-e)*v+G c+Z ((x+w)/2) := by
    unfold hF avgF pairF
    rw [z0,G0,F0,zb,za,F1,Fb]
    change 3*((F v+G ((1+(1+a-e))/2)+Z ((x+w)/2))/3)=_
    rw [Fv,show (1+(1+a-e))/2=c by dsimp [c]; ring]
    ring
  have RR : 6*rF F G Z=2*(a+(1-e)*v)+G 1+G (1+a-e)+Z x+Z w := by
    unfold rF pairF
    rw [z0,G0,F0,zb,za,Fb]
    change 6*((F (G 1)+F 1+G 1+G (F 1)+Z x+Z w)/6)=_
    rw [F1] at Fg ⊢
    linarith only [Fg]
  have Yj := shoulder_mixture_tent Y (a:=a-e) ae.le
  change G 1+G (1+(a-e))-2*G ((1+(1+(a-e)))/2)=d at Yj
  rw [show 1+(a-e)=1+a-e by ring,show (1+(1+a-e))/2=c by dsimp [c]; ring] at Yj
  have xw : w≤x := w1.trans xb
  have Zj := peak_jensen (c:=1) (x:=x) (y:=w) xw
  rw [max_eq_right (sub_nonneg.mpr xb),max_eq_right (sub_nonneg.mpr w1)] at Zj
  change Z x+Z w-2*Z ((x+w)/2)=min (x-1) (1-w) at Zj
  have DD : 6*(rF F G Z-hF F G Z)=d+min (x-1) (1-w) := by
    linarith only [RR,HH,Yj,Zj]
  have lv : v=1+f/2 := by dsimp [v]; rw [G1]; ring
  rw [lv] at HH
  have GC : c≤G c := stop_ge_level Y c
  have ZC : 1≤Z ((x+w)/2) := le_max_left _ _
  have Hbound : a+(1-e)*(1+f/2)+c+1≤3*hF F G Z := by linarith only [HH,GC,ZC]
  exact finite_peak_bounds a1 e0.le e1 pq df dp wb wf Hbound DD

#print axioms rare_actual_finite_envelope
end
end OrderValue
