import MathProofs.OrderValueTwoSure.TwoSureBound
import MathProofs.OrderValueTwoSure.TwoSureStrictStage
namespace TwoSureSharp
open OrderValue
open MeasureTheory
noncomputable section

private theorem stage_two_strict {n} (X : Law n) (m : mu X=1) (y : ℝ) (hy : 0<y)
  (ha : 0<A2 (stop X 1-1) y) :
  let x := stop X 1-1
  let k := stop X (1+y)-(1+y)
  stop X (1+2*y/3)>1+2*y/3+c*k+(1-c)*A2 x y := by
  dsimp only
  let x := stop X 1-1
  let k := stop X (1+y)-(1+y)
  let a := A2 x y
  have a0 : 0<a := ha
  have k0 : 0≤k := sub_nonneg.mpr (stop_ge_level X _)
  have t2 := stop_lower_line X m (1+2*y/3) (by linarith)
  have lip := stop_lip_right X (1+2*y/3) (1+y) (by linarith)
  have gea : a≤stop X (1+2*y/3)-(1+2*y/3) := by
    dsimp [a,A2]; apply max_le
    · linarith only [stop_ge_level X (1+2*y/3)]
    · dsimp [x]; nlinarith only [t2]
  have gek : k≤stop X (1+2*y/3)-(1+2*y/3) := by dsimp [k]; linarith only [lip]
  change stop X (1+2*y/3)>1+2*y/3+c*k+(1-c)*a
  rcases lt_trichotomy k a with h|h|h
  · have P := mul_pos c_bounds.1 (sub_pos.mpr h); nlinarith only [P,gea]
  · have kp : 0<k := by rw [h]; exact a0
    have H := stop_lip_right_strict X (1+2*y/3) (1+y) (by linarith) (by dsimp [k] at kp; linarith)
    have E : k=stop X (1+y)-(1+y) := rfl
    have J : a<stop X (1+2*y/3)-(1+2*y/3) := by linarith only [H,h,E]
    rw [h,show 1+2*y/3+c*a+(1-c)*a=1+2*y/3+a by ring]
    linarith only [J]
  · have P := mul_pos (sub_pos.mpr c_bounds.2) (sub_pos.mpr h); nlinarith only [P,gek]

private theorem scalar_zero_strict (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (h : x=0 ∨ y=0) : c*D x y<N x y := by
  have eA2 (t : ℝ) (ht : 0≤t) : A2 0 t=0 := by unfold A2; apply max_eq_left; nlinarith only [ht]
  have eA1 (t : ℝ) (ht : 0≤t) : A1 0 t=0 := by unfold A1; apply max_eq_left; nlinarith only [ht]
  have eB2 (t : ℝ) (ht : 0≤t) : A2 t 0=t := by unfold A2; simpa only [mul_zero,zero_mul,zero_div,sub_zero] using max_eq_right ht
  have eB1 (t : ℝ) (ht : 0≤t) : A1 t 0=t := by unfold A1; simpa only [mul_zero,zero_mul,zero_div,sub_zero] using max_eq_right ht
  rcases h with rfl|rfl
  · unfold D N; rw [eA2 y hy,eA1 y hy,eB2 y hy,eB1 y hy]
    have P := mul_pos (sub_pos.mpr c_bounds.2) (show 0<4+3*y by linarith)
    nlinarith only [P]
  · unfold D N; rw [eA2 x hx,eA1 x hx,eB2 x hx,eB1 x hx]
    have P := mul_pos (sub_pos.mpr c_bounds.2) (show 0<4+3*x by linarith)
    nlinarith only [P]

theorem two_sure_finite_signed_strict {n m} (X : Law n) (Y : Law m) (mx : mu X=1) (my : mu Y=1) :
  c*r4F (stop X) (stop Y) sure sure<h4F (stop X) (stop Y) sure sure := by
  let x := stop X 1-1
  let y := stop Y 1-1
  have x0 : 0≤x := by dsimp [x]; linarith only [stop_ge_mu X 1,mx]
  have y0 : 0≤y := by dsimp [y]; linarith only [stop_ge_mu Y 1,my]
  have x1 : x≤1 := by dsimp [x]; linarith only [stop_le_mean_plus X 1 (by norm_num),mx]
  have y1 : y≤1 := by dsimp [y]; linarith only [stop_le_mean_plus Y 1 (by norm_num),my]
  have Xg (t : ℝ) : 1≤stop X t := by rw [←mx]; exact stop_ge_mu X t
  have Yg (t : ℝ) : 1≤stop Y t := by rw [←my]; exact stop_ge_mu Y t
  have X0 : stop X 0=1 := (stop_at_zero X).trans mx
  have Y0 : stop Y 0=1 := (stop_at_zero Y).trans my
  have H := two_sure_H (stop X) (stop Y) X0 Y0 Xg Yg
  have R := two_sure_R (stop X) (stop Y) X0 Y0 Xg Yg
  change 4*h4F (stop X) (stop Y) sure sure=Hform (stop X) (stop Y) x y at H
  change 4*r4F (stop X) (stop Y) sure sure=Rform (stop X) (stop Y) x y at R
  have K := two_sure_scalar_bound x y x0 y0 x1 y1
  obtain ⟨X2,X1⟩ := stage_two_bounds X mx y y0
  obtain ⟨Y2,Y1⟩ := stage_two_bounds Y my x x0
  change stop X (1+2*y/3) ≥ 1+2*y/3+c*(stop X (1+y)-(1+y))+(1-c)*A2 x y at X2
  change stop X (1+y/2) ≥ 1+y/2+A1 x y at X1
  change stop Y (1+2*x/3) ≥ 1+2*x/3+c*(stop Y (1+x)-(1+x))+(1-c)*A2 y x at Y2
  change stop Y (1+x/2) ≥ 1+x/2+A1 y x at Y1
  unfold Hform at H; unfold Rform at R
  have Rmul := congrArg (fun t : ℝ => c*t) R
  by_cases z : x=0 ∨ y=0
  · have J := scalar_zero_strict x y x0 y0 z
    unfold D N at J
    nlinarith only [H,Rmul,J,X2,X1,Y2,Y1]
  · have xp : 0<x := lt_of_le_of_ne x0 (Ne.symm (fun h=>z (Or.inl h)))
    have yp : 0<y := lt_of_le_of_ne y0 (Ne.symm (fun h=>z (Or.inr h)))
    unfold D N at K
    rcases le_total x y with h|h
    · have a : 0<A2 y x := by unfold A2; apply lt_of_lt_of_le _ (le_max_right _ _); nlinarith only [h,yp,mul_nonneg x0 y0]
      have J := stage_two_strict Y my x xp a
      change stop Y (1+2*x/3)>1+2*x/3+c*(stop Y (1+x)-(1+x))+(1-c)*A2 y x at J
      nlinarith only [H,Rmul,K,X2,X1,J,Y1]
    · have a : 0<A2 x y := by unfold A2; apply lt_of_lt_of_le _ (le_max_right _ _); nlinarith only [h,xp,mul_nonneg x0 y0]
      have J := stage_two_strict X mx y yp a
      change stop X (1+2*y/3)>1+2*y/3+c*(stop X (1+y)-(1+y))+(1-c)*A2 x y at J
      nlinarith only [H,Rmul,K,J,X1,Y2,Y1]

theorem two_sure_finite_ratio_strict {n m} (X : Law n) (Y : Law m) (mx : mu X=1) (my : mu Y=1) :
  c<h4F (stop X) (stop Y) sure sure/r4F (stop X) (stop Y) sure sure := by
  have Xg (t : ℝ) : 1≤stop X t := by rw [←mx]; exact stop_ge_mu X t
  have Yg (t : ℝ) : 1≤stop Y t := by rw [←my]; exact stop_ge_mu Y t
  have R := two_sure_R (stop X) (stop Y) ((stop_at_zero X).trans mx) ((stop_at_zero Y).trans my) Xg Yg
  unfold Rform at R
  have Rp : 0<r4F (stop X) (stop Y) sure sure := by linarith only [R,Xg 1,Yg 1,Xg (1+(stop Y 1-1)),Yg (1+(stop X 1-1))]
  exact (lt_div_iff₀ Rp).2 (two_sure_finite_signed_strict X Y mx my)

theorem two_sure_integrable_ratio_strict {ΩA ΩB : Type*} [MeasurableSpace ΩA] [MeasurableSpace ΩB]
  (PA : Measure ΩA) (PB : Measure ΩB) [IsProbabilityMeasure PA] [IsProbabilityMeasure PB]
  (XA : ΩA→ℝ) (XB : ΩB→ℝ) (ha : Measurable XA) (hb : Measurable XB)
  (ia : Integrable XA PA) (ib : Integrable XB PB)
  (na : ∀ᵐ t ∂PA,0≤XA t) (nb : ∀ᵐ t ∂PB,0≤XB t)
  (ma : integralStage PA XA 0=1) (mb : integralStage PB XB 0=1) :
  c<h4F (integralStage PA XA) (integralStage PB XB) sure sure /
    r4F (integralStage PA XA) (integralStage PB XB) sure sure := by
  let A := integralStage PA XA
  let B := integralStage PB XB
  have sn (t : ℝ) (_ : 0≤t) : 0≤sure t := (by norm_num : (0:ℝ)≤1).trans (le_max_left _ _)
  obtain ⟨LA,LA0,LAp⟩ := integral_stage_eleven_point_panel_ae PA XA ha ia na (fourPanel B sure sure)
    (fourPanel_nonneg _ _ _ (stage_at_nonneg PB XB) sn sn)
  obtain ⟨LB,LB0,LBp⟩ := integral_stage_eleven_point_panel_ae PB XB hb ib nb (fourPanel A sure sure)
    (fourPanel_nonneg _ _ _ (stage_at_nonneg PA XA) sn sn)
  have LAz : stop LA 0=A 0 := (stop_at_zero LA).trans LA0
  have LBz : stop LB 0=B 0 := (stop_at_zero LB).trans LB0
  obtain ⟨H,R⟩ := four_panel_matches A B sure sure (stop LA) (stop LB) sure sure LAz LBz rfl rfl LAp LBp (fun _=>rfl) (fun _=>rfl)
  change c<h4F A B sure sure/r4F A B sure sure
  rw [←H,←R]
  exact two_sure_finite_ratio_strict LA LB (LA0.trans ma) (LB0.trans mb)

#print axioms two_sure_finite_signed_strict
#print axioms two_sure_finite_ratio_strict
#print axioms two_sure_integrable_ratio_strict
end
end TwoSureSharp
