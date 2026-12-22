import MathProofs.EqualMeansFrontier.EqualMeansLocalTailQuant
import MathProofs.EqualMeansFrontier.TailPositive
import MathProofs.EqualMeansFrontier.EqualMeansQuantTransfer
namespace OrderValue
noncomputable section

/-- Sharp equal-mean bound is strictly unattained in the local critical rectangle. -/
theorem equal_local_finite_strict {n m t : ℕ} (X : Law n) (Y : Law m) (Z : Law t)
    (mx : mu X=1) (my : mu Y=1) (mz : mu Z=1)
    {a b c : ℝ} (ha : stop X 1=1+a) (hb : stop Y 1=1+b) (hc : stop Z 1=1+c)
    (a0 : 0≤a) (a1 : a≤1/100) (b0 : 27/100≤b) (b1 : b≤57/200)
    (c0 : 94/125≤c) (c1 : c≤781/1000) :
    4*equalFrontierLambda*rF (stop X) (stop Y) (stop Z) <
      (4*equalFrontierLambda+1)*hF (stop X) (stop Y) (stop Z) := by
  have P := equal_frontier_local_finite_margin X Y Z mx my mz ha hb hc a0 a1 b0 b1 c0 c1
  have tail : 0<tailProbability Z (1+b) :=
    tailProbability_pos_of_stop Z (by linarith) (by rw [hc]; linarith)
  have k0 : 0<equalFrontierLambda := by linarith [equalFrontier_lambda_range.1]
  have Q := mul_pos (mul_pos k0 (show 0<b-a by linarith)) tail
  linarith only [P,Q,abs_nonneg (b-c/(2+c)),sq_nonneg (c-equalFrontierC),a0]

/-- From the classification certificate, no finite unit-mean law with sorted
one-stop values attains the limiting sharp constant. -/
theorem equal_unit_sorted_strict_from_cover
    (C : ∀ a b c : ℝ, 0≤a → a≤b → b≤c → c≤1 →
      equalFrontierBox a b c ∨ ∃ j : Fin 4, 0≤equalFrontierPoly j equalFrontierUpper a b c)
    {n m t : ℕ} (X : Law n) (Y : Law m) (Z : Law t)
    (mx : mu X=1) (my : mu Y=1) (mz : mu Z=1)
    (xy : stop X 1≤stop Y 1) (yz : stop Y 1≤stop Z 1) :
    4*equalFrontierLambda*rF (stop X) (stop Y) (stop Z) <
      (4*equalFrontierLambda+1)*hF (stop X) (stop Y) (stop Z) := by
  let a := stop X 1-1
  let b := stop Y 1-1
  let c := stop Z 1-1
  have ha : stop X 1=1+a := by dsimp [a]; ring
  have hb : stop Y 1=1+b := by dsimp [b]; ring
  have hc : stop Z 1=1+c := by dsimp [c]; ring
  have a0 : 0≤a := by dsimp [a]; exact sub_nonneg.mpr (mx ▸ stop_ge_mu X 1)
  have ab : a≤b := sub_le_sub_right xy 1
  have bc : b≤c := sub_le_sub_right yz 1
  have c1 : c≤1 := by dsimp [c]; linarith only [stop_one_le_two_of_unit Z mz]
  rcases eq_or_lt_of_le (a0.trans (ab.trans bc)) with he | cp
  · have C0 : c=0 := he.symm
    have B0 : b=0 := by linarith only [a0,ab,bc,C0]
    have A0 : a=0 := by linarith only [a0,ab,B0]
    have H := equal_unit_envelope_margin X Y Z mx my mz
    rw [ha,hb,hc,A0,B0,C0] at H
    norm_num [symFrontierSum,equalStageEnvelope] at H
    linarith only [H]
  rcases C a b c a0 ab bc c1 with L | ⟨j,J⟩
  · exact equal_local_finite_strict X Y Z mx my mz ha hb hc a0 L.1 L.2.1 L.2.2.1 L.2.2.2.1 L.2.2.2.2
  · have M := equal_unit_sorted_polynomial_margin X Y Z mx my mz ha hb hc a0 ab bc cp j J
    linarith only [M,equalFrontierOutsideMargin_pos]

#print axioms equal_local_finite_strict
#print axioms equal_unit_sorted_strict_from_cover
end
end OrderValue
