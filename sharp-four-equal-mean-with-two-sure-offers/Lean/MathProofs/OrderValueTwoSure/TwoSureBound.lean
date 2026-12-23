import MathProofs.OrderValueTwoSure.TwoSureSharpScalar
import MathProofs.OrderValueTwoSure.TwoSureStage
namespace TwoSureSharp
open OrderValue
open MeasureTheory
noncomputable section

private theorem max_signed (k u : ℝ) (hk : 0≤k) : c*k+(1-c)*max 0 u≤max k u := by
  have h1 : max 0 u≤max k u := max_le_max hk le_rfl
  have h2 : k≤max k u := le_max_left _ _
  have t1 := mul_nonneg c_bounds.1.le (sub_nonneg.mpr h2)
  have t2 := mul_nonneg (sub_nonneg.mpr c_bounds.2.le) (sub_nonneg.mpr h1)
  nlinarith only [t1,t2]

theorem stage_two_bounds {n} (X : Law n) (m : mu X=1) (y : ℝ) (hy : 0≤y) :
  let x := stop X 1-1
  let k := stop X (1+y)-(1+y)
  stop X (1+2*y/3) ≥ 1+2*y/3+c*k+(1-c)*A2 x y ∧
  stop X (1+y/2) ≥ 1+y/2+A1 x y := by
  dsimp only
  let x := stop X 1-1
  let k := stop X (1+y)-(1+y)
  have k0 : 0≤k := sub_nonneg.mpr (stop_ge_level X _)
  have l2 := stop_lower_line X m (1+2*y/3) (by linarith)
  have l1 := stop_lower_line X m (1+y/2) (by linarith)
  have lip := stop_lip_right X (1+2*y/3) (1+y) (by linarith)
  have ge2 : max k (x-(1-x)*2*y/3)≤stop X (1+2*y/3)-(1+2*y/3) := by
    apply max_le
    · dsimp [k]; linarith only [lip]
    · dsimp [x]; nlinarith only [l2]
  have s2 := (max_signed k (x-(1-x)*2*y/3) k0).trans ge2
  have ge1 : A1 x y≤stop X (1+y/2)-(1+y/2) := by
    unfold A1; apply max_le
    · linarith only [stop_ge_level X (1+y/2)]
    · dsimp [x]; nlinarith only [l1]
  constructor
  · change stop X (1+2*y/3) ≥ 1+2*y/3+c*k+(1-c)*A2 x y
    unfold A2; linarith only [s2]
  · change stop X (1+y/2) ≥ 1+y/2+A1 x y
    linarith only [ge1]

theorem two_sure_finite_signed {n m} (X : Law n) (Y : Law m) (mx : mu X=1) (my : mu Y=1) :
  c*r4F (stop X) (stop Y) sure sure≤h4F (stop X) (stop Y) sure sure := by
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
  unfold Hform at H; unfold Rform at R; unfold D N at K
  have Rmul := congrArg (fun t : ℝ => c*t) R
  nlinarith only [H,Rmul,K,X2,X1,Y2,Y1]

theorem two_sure_finite_ratio {n m} (X : Law n) (Y : Law m) (mx : mu X=1) (my : mu Y=1) :
  c≤h4F (stop X) (stop Y) sure sure/r4F (stop X) (stop Y) sure sure := by
  have Xg (t : ℝ) : 1≤stop X t := by rw [←mx]; exact stop_ge_mu X t
  have Yg (t : ℝ) : 1≤stop Y t := by rw [←my]; exact stop_ge_mu Y t
  have R := two_sure_R (stop X) (stop Y) ((stop_at_zero X).trans mx) ((stop_at_zero Y).trans my) Xg Yg
  unfold Rform at R
  have Rp : 0<r4F (stop X) (stop Y) sure sure := by linarith only [R,Xg 1,Yg 1,Xg (1+(stop Y 1-1)),Yg (1+(stop X 1-1))]
  exact (le_div_iff₀ Rp).2 (two_sure_finite_signed X Y mx my)

theorem two_sure_integrable_ratio {ΩA ΩB : Type*} [MeasurableSpace ΩA] [MeasurableSpace ΩB]
  (PA : Measure ΩA) (PB : Measure ΩB) [IsProbabilityMeasure PA] [IsProbabilityMeasure PB]
  (XA : ΩA→ℝ) (XB : ΩB→ℝ) (ha : Measurable XA) (hb : Measurable XB)
  (ia : Integrable XA PA) (ib : Integrable XB PB)
  (na : ∀ᵐ t ∂PA,0≤XA t) (nb : ∀ᵐ t ∂PB,0≤XB t)
  (ma : integralStage PA XA 0=1) (mb : integralStage PB XB 0=1) :
  c≤h4F (integralStage PA XA) (integralStage PB XB) sure sure /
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
  change c≤h4F A B sure sure/r4F A B sure sure
  rw [←H,←R]
  exact two_sure_finite_ratio LA LB (LA0.trans ma) (LB0.trans mb)

#print axioms two_sure_finite_signed
#print axioms two_sure_finite_ratio
#print axioms two_sure_integrable_ratio
end
end TwoSureSharp
