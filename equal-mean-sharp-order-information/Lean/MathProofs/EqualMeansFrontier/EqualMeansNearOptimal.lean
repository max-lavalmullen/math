import MathProofs.EqualMeansFrontier.EqualMeansTailEscape
namespace OrderValue
noncomputable section

def equalUnitGap {n m t : ℕ} (X : Law n) (Y : Law m) (Z : Law t) : ℝ :=
  3*((4*equalFrontierLambda+1)*hF (stop X) (stop Y) (stop Z)-
        4*equalFrontierLambda*rF (stop X) (stop Y) (stop Z))

theorem outsideMargin_le_three : equalFrontierOutsideMargin ≤ 3 := by
  have Kp : 0<equalFrontierUpper := by norm_num [equalFrontierUpper]
  have kp : 0≤equalFrontierLambda := by linarith [equalFrontier_lambda_range.1]
  unfold equalFrontierOutsideMargin
  linarith only [div_nonneg kp Kp.le]

/-- Every sufficiently close-to-sharp finite normalized triple, with sorted
one-stop values, lies in the critical rectangle, conditional on the global cover. -/
theorem equal_near_optimal_localize (cover : EqualMeanClassifies)
    {n m t : ℕ} (X : Law n) (Y : Law m) (Z : Law t)
    (mx : mu X=1) (my : mu Y=1) (mz : mu Z=1)
    {a b c : ℝ} (ha : stop X 1=1+a) (hb : stop Y 1=1+b) (hc : stop Z 1=1+c)
    (ab : a≤b) (bc : b≤c)
    (hs : equalUnitGap X Y Z < equalFrontierOutsideMargin) :
    0≤a ∧ equalFrontierBox a b c := by
  have a0 : 0≤a := by
    have H := mx ▸ stop_ge_mu X 1
    rw [ha] at H
    linarith
  have c1 : c≤1 := by
    have H := stop_one_le_two_of_unit Z mz
    rw [hc] at H
    linarith
  refine ⟨a0,?_⟩
  rcases eq_or_lt_of_le (a0.trans (ab.trans bc)) with he | cp
  · have C0 : c=0 := he.symm
    have B0 : b=0 := by linarith only [a0,ab,bc,C0]
    have A0 : a=0 := by linarith only [a0,ab,B0]
    have H := equal_unit_envelope_margin X Y Z mx my mz
    rw [ha,hb,hc,A0,B0,C0] at H
    norm_num [symFrontierSum,equalStageEnvelope] at H
    unfold equalUnitGap at hs
    linarith only [H,hs,outsideMargin_le_three]
  rcases cover a b c a0 ab bc c1 with L | ⟨j,J⟩
  · exact L
  · have M := equal_unit_sorted_polynomial_margin X Y Z mx my mz ha hb hc a0 ab bc cp j J
    exact False.elim ((not_lt_of_ge M) hs)

theorem equal_near_optimal_escape (cover : EqualMeanClassifies)
    {n m t : ℕ} (X : Law n) (Y : Law m) (Z : Law t)
    (mx : mu X=1) (my : mu Y=1) (mz : mu Z=1)
    {a b c ε R : ℝ} (ha : stop X 1=1+a) (hb : stop Y 1=1+b) (hc : stop Z 1=1+c)
    (ab : a≤b) (bc : b≤c) (R0 : 0≤R)
    (hε : equalUnitGap X Y Z ≤ ε) (hs : ε<equalFrontierOutsideMargin) :
    a≤5*ε ∧ |b-c/(2+c)|≤ε ∧ 3*(c-equalFrontierC)^2≤ε ∧
      tailProbability Z (1+b)≤ε/2 ∧
      c-b-R*ε/2≤tailMeanAbove Z R := by
  obtain ⟨a0,box⟩ := equal_near_optimal_localize cover X Y Z mx my mz ha hb hc ab bc (hε.trans_lt hs)
  exact equal_local_tail_escape X Y Z mx my mz ha hb hc a0 box.1 box.2.1 box.2.2.1
    box.2.2.2.1 box.2.2.2.2 R0 hε

#print axioms outsideMargin_le_three
#print axioms equal_near_optimal_localize
#print axioms equal_near_optimal_escape
end
end OrderValue
