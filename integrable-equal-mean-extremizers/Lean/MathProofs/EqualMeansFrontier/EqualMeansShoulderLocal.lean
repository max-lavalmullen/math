import MathProofs.EqualMeansFrontier.EqualMeansShoulderOvershoot
import MathProofs.EqualMeansFrontier.EqualMeansLocalTailQuant
import MathProofs.EqualMeansFrontier.EqualMeansOutsideMargin
namespace OrderValue
noncomputable section

theorem equal_local_high_is_active {a b c : ℝ}
    (a0 : 0≤a) (a1 : a≤1/100) (b0 : 27/100≤b) (b1 : b≤57/200)
    (c0 : 94/125≤c) (c1 : c≤781/1000) :
    equalStageEnvelope (4*equalFrontierLambda) c (1+a) (1+b)=equalFrontierHigh equalFrontierLambda c a b := by
  let k := equalFrontierLambda
  have k7 : 7≤k := by linarith [equalFrontier_lambda_range.1]
  have k8 : k≤8 := by linarith [equalFrontier_lambda_range.2]
  have s : 0<a+b := by linarith
  have ba : 0≤b-a := by linarith
  have rat : (1/2:ℝ)≤(b-a)/(a+b) := by
    apply (le_div_iff₀ s).2
    linarith
  have prod : (21/4:ℝ)≤2*k*(b-a)/(a+b)*c := by
    have H := mul_le_mul (show (14:ℝ)≤2*k by linarith) rat (by norm_num : (0:ℝ)≤1/2)
      (by linarith : 0≤2*k)
    have J := mul_le_mul H (show (3/4:ℝ)≤c by linarith) (by norm_num : (0:ℝ)≤3/4) ((by norm_num : (0:ℝ)≤14*(1/2)).trans H)
    rw [show 2*k*((b-a)/(a+b))=2*k*(b-a)/(a+b) by ring] at J
    norm_num at J
    exact J
  have low : quantLow k c a b≤0 := by
    unfold quantLow
    have E : 2*k*(b-a)*c/(a+b)=2*k*(b-a)/(a+b)*c := by ring
    rw [E]
    linarith only [prod,a1,b1]
  have penalty : (a+b)/2+k*(b-a)≤3 := by
    have H := mul_le_mul k8 (show b-a≤3/10 by linarith) ba (by norm_num : (0:ℝ)≤8)
    linarith only [H,a1,b1]
  have Q : ((a+b)/2+k*(b-a))*(1-c)≤(3/4:ℝ) := by
    have P := mul_le_mul penalty (show 1-c≤1/4 by linarith) (by linarith : 0≤1-c) (by norm_num : (0:ℝ)≤3)
    norm_num at P
    exact P
  have high : 0≤equalFrontierHigh k c a b := by
    unfold equalFrontierHigh
    linarith only [Q,a0,b0,c0]
  have E1 : (1+a+(1+b))/2-(4*k)*((1+b-(1+a))/(4*((1+a+(1+b))/2-1)))*c = quantLow k c a b := by
    unfold quantLow
    field_simp [s.ne',show 1+a+(1+b)-2 ≠ 0 by linarith]
    <;> ring
  have E2 : (1+a+(1+b))/2+c-((1+a+(1+b))/2-1+4*k*((1+b-(1+a))/4))*(1-c)=equalFrontierHigh k c a b := by
    unfold equalFrontierHigh
    ring
  change equalStageEnvelope (4*k) c (1+a) (1+b)=equalFrontierHigh k c a b
  unfold equalStageEnvelope
  dsimp only
  rw [if_pos (show 1<(1+a+(1+b))/2 by linarith),E1,E2,max_eq_right (low.trans high)]

/-- The gap controls overshoot above the middle shoulder, capped at the upper cutoff. -/
theorem equal_local_unit_overshoot_margin {n m t : ℕ} (X : Law n) (Y : Law m) (Z : Law t)
    (mx : mu X=1) (my : mu Y=1) (mz : mu Z=1)
    {a b c : ℝ} (ha : stop X 1=1+a) (hb : stop Y 1=1+b) (hc : stop Z 1=1+c)
    (a0 : 0≤a) (a1 : a≤1/100) (b0 : 27/100≤b) (b1 : b≤57/200)
    (c0 : 94/125≤c) (c1 : c≤781/1000) :
    a/5+|b-c/(2+c)|+3*(c-equalFrontierC)^2+
      2*equalFrontierLambda*boundedShoulderOvershoot Z (1+(a+b)/2) (1+b) ≤
      3*((4*equalFrontierLambda+1)*hF (stop X) (stop Y) (stop Z)-
        4*equalFrontierLambda*rF (stop X) (stop Y) (stop Z)) := by
  let k := equalFrontierLambda
  let K := 4*k
  have K0 : 0≤K := by dsimp [K,k]; linarith [equalFrontier_lambda_range.1]
  have P := equal_frontier_local_quantitative a0 a1 b0 b1 c0 c1
  have A := equalStageEnvelope_le X mx (show 1≤1+b by linarith) (show 1+b≤1+c by linarith) K0
  have B := equalStageEnvelope_le Y my (show 1≤1+a by linarith) (show 1+a≤1+c by linarith) K0
  have C := stage_unit_equal_mean_second_overshoot Z mz (show 1≤1+a by linarith) (show 1+a≤1+b by linarith) K0
  rw [ha,show 1+a-1=a by ring] at A
  rw [hb,show 1+b-1=b by ring] at B
  rw [hc,show 1+c-1=c by ring] at C
  have C' : equalFrontierHigh k c a b+2*k*boundedShoulderOvershoot Z (1+(a+b)/2) (1+b) ≤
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

#print axioms equal_local_high_is_active
#print axioms equal_local_unit_overshoot_margin
end
end OrderValue
