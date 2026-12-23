import MathProofs.EqualMeansFrontier.EqualMeansShoulderLocal
import MathProofs.EqualMeansFrontier.EqualMeansShoulderCold
namespace OrderValue
noncomputable section
theorem equal_local_unit_cold_margin {n m t : ℕ} (X : Law n) (Y : Law m) (Z : Law t)
    (mx : mu X=1) (my : mu Y=1) (mz : mu Z=1)
    {a b c : ℝ} (ha : stop X 1=1+a) (hb : stop Y 1=1+b) (hc : stop Z 1=1+c)
    (a0 : 0≤a) (a1 : a≤1/100) (b0 : 27/100≤b) (b1 : b≤57/200)
    (c0 : 94/125≤c) (c1 : c≤781/1000) :
    a/5+|b-c/(2+c)|+3*(c-equalFrontierC)^2+
      ((a+b)/2+equalFrontierLambda*(b-a))*coldMean Z+shoulderShortfall Z (1+(a+b)/2) ≤
      3*((4*equalFrontierLambda+1)*hF (stop X) (stop Y) (stop Z)-
        4*equalFrontierLambda*rF (stop X) (stop Y) (stop Z)) := by
  let k := equalFrontierLambda
  let K := 4*k
  have K0 : 0≤K := by dsimp [K,k]; linarith [equalFrontier_lambda_range.1]
  have P := equal_frontier_local_quantitative a0 a1 b0 b1 c0 c1
  have A := equalStageEnvelope_le X mx (show 1≤1+b by linarith) (show 1+b≤1+c by linarith) K0
  have B := equalStageEnvelope_le Y my (show 1≤1+a by linarith) (show 1+a≤1+c by linarith) K0
  have C := stage_unit_equal_mean_second_low_cold Z mz (show 1≤1+a by linarith) (show 1+a≤1+b by linarith) K0
  rw [ha,show 1+a-1=a by ring] at A
  rw [hb,show 1+b-1=b by ring] at B
  rw [hc,show 1+c-1=c by ring] at C
  have C' : equalFrontierHigh k c a b+((a+b)/2+k*(b-a))*coldMean Z+shoulderShortfall Z (1+(a+b)/2) ≤
      stop Z ((1+a+(1+b))/2)-K*((stop Z (1+a)+stop Z (1+b))/2-stop Z ((1+a+(1+b))/2)) := by
    rw [show 1+(a+b)/2=(1+a+(1+b))/2 by ring]
    convert C using 1
    unfold equalFrontierHigh K
    ring
  rw [equal_local_high_is_active a0 a1 b0 b1 c0 c1] at P
  unfold hF rF avgF pairF
  simp only [stop_zero_eq,mx,my,mz,ha,hb,hc]
  rw [show (1+c+(1+a))/2=(1+a+(1+c))/2 by ring]
  dsimp only [K,k] at A B C'
  linarith only [P,A,B,C']


#print axioms equal_local_unit_cold_margin
end
end OrderValue
