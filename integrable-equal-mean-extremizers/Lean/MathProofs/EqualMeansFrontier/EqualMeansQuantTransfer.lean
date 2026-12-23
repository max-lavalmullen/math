import MathProofs.OrderValueEqualMeansTransfer
import MathProofs.EqualMeansFrontier.EqualMeansOutsideMargin
namespace OrderValue
noncomputable section

theorem equal_unit_envelope_margin {n m t : ℕ} (X : Law n) (Y : Law m) (Z : Law t)
    (mx : mu X=1) (my : mu Y=1) (mz : mu Z=1) :
    symFrontierSum (stop X 1-1) (stop Y 1-1) (stop Z 1-1) ≤
      3*((4*equalFrontierLambda+1)*hF (stop X) (stop Y) (stop Z)-
        4*equalFrontierLambda*rF (stop X) (stop Y) (stop Z)) := by
  have x1 : 1≤stop X 1 := mx ▸ stop_ge_mu X 1
  have y1 : 1≤stop Y 1 := my ▸ stop_ge_mu Y 1
  have z1 : 1≤stop Z 1 := mz ▸ stop_ge_mu Z 1
  have k0 : 0≤4*equalFrontierLambda := by linarith [equalFrontier_lambda_range.1]
  have A := equalStageEnvelope_pair X mx y1 z1 k0
  have B := equalStageEnvelope_pair Y my z1 x1 k0
  have C := equalStageEnvelope_pair Z mz x1 y1 k0
  unfold symFrontierSum hF rF avgF pairF
  simp only [stop_zero_eq,mx,my,mz,min_sub_sub_right,max_sub_sub_right,
    show ∀ x : ℝ, 1+(x-1)=x by intro x; ring]
  linarith only [A,B,C]

theorem equal_unit_sorted_polynomial_margin {n m t : ℕ} (X : Law n) (Y : Law m) (Z : Law t)
    (mx : mu X=1) (my : mu Y=1) (mz : mu Z=1)
    {a b c : ℝ} (ha : stop X 1=1+a) (hb : stop Y 1=1+b) (hc : stop Z 1=1+c)
    (a0 : 0≤a) (ab : a≤b) (bc : b≤c) (cp : 0<c)
    (j : Fin 4) (h : 0≤equalFrontierPoly j equalFrontierUpper a b c) :
    equalFrontierOutsideMargin ≤
      3*((4*equalFrontierLambda+1)*hF (stop X) (stop Y) (stop Z)-
        4*equalFrontierLambda*rF (stop X) (stop Y) (stop Z)) := by
  have A := equal_frontier_polynomial_margin a0 (a0.trans ab) cp j h
  have B := equal_unit_envelope_margin X Y Z mx my mz
  rw [ha,hb,hc,show 1+a-1=a by ring,show 1+b-1=b by ring,show 1+c-1=c by ring] at B
  unfold symFrontierSum at B
  rw [min_eq_left bc,max_eq_right bc,min_eq_right (ab.trans bc),max_eq_left (ab.trans bc),
    min_eq_left ab,max_eq_right ab] at B
  exact A.trans B

#print axioms equal_unit_envelope_margin
#print axioms equal_unit_sorted_polynomial_margin
end
end OrderValue
