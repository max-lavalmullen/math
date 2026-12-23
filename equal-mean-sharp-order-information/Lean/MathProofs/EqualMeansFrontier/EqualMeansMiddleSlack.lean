import MathProofs.EqualMeansFrontier.EqualMeansBulkLimit
namespace OrderValue
noncomputable section
set_option maxHeartbeats 900000
private def low (k e l u : ℝ) : ℝ := 1+(l+u)/2-2*k*(u-l)*e/(l+u)
private lemma low_le_env {k e l u : ℝ} (p : 0<l+u) :
    low k e l u ≤ equalStageEnvelope (4*k) e (1+l) (1+u) := by
  have h : 1<((1+l)+(1+u))/2 := by linarith
  unfold equalStageEnvelope
  dsimp
  rw [if_pos h]
  apply le_trans _ (le_max_left _ _)
  unfold low
  have n : l+u≠0 := ne_of_gt p
  rw [show 4*(((1+l)+(1+u))/2-1)=2*(l+u) by ring]
  apply le_of_eq
  field_simp [n]
  <;> ring

private lemma high_le_env (k e l u : ℝ) :
    equalFrontierHigh k e l u ≤ equalStageEnvelope (4*k) e (1+l) (1+u) := by
  have H : equalFrontierHigh k e l u =
      ((1+l)+(1+u))/2+e-((((1+l)+(1+u))/2)-1+4*k*((1+u-(1+l))/4))*(1-e) := by
    unfold equalFrontierHigh
    ring
  unfold equalStageEnvelope
  dsimp
  rw [H]
  split
  · exact le_max_right _ _
  · exact le_rfl

private def B1 (k a b c : ℝ) := low k a b c+low k b a c+equalFrontierHigh k c a b
private def B2 (k a b c : ℝ) := low k a b c+equalFrontierHigh k b a c+equalFrontierHigh k c a b

private lemma compare_a_quant {k a b c : ℝ}
    (ka : 772/100≤k) (kb : k≤7721/1000)
    (a0 : 0≤a) (a1 : a≤1/100) (b0 : 27/100≤b) (b1 : b≤57/200)
    (c0 : 94/125≤c) (c1 : c≤781/1000) :
    B1 k 0 b c+a/5≤B1 k a b c ∧ B2 k 0 b c+a/5≤B2 k a b c := by
  have p : 0<b+c := by linarith
  have q : 0<a+c := by linarith
  have q0 : 0<c := by linarith
  have du : (c-b)/(b+c)≤511/1051 := by
    apply (div_le_iff₀ p).2
    linarith
  have d0 : 0≤(c-b)/(b+c) := div_nonneg (by linarith) p.le
  have d : 2*k*((c-b)/(b+c))≤(2*(7721/1000)*(511/1051):ℝ) :=
    mul_le_mul (by linarith) du d0 (by norm_num)
  have e1 : (27/100)/(791/1000)≤b/(a+c) := by
    apply (le_div_iff₀ q).2
    norm_num
    linarith
  have e2 : (4*(772/100)*((27/100)/(791/1000)):ℝ)≤4*k*(b/(a+c)) :=
    mul_le_mul (by linarith) e1 (by norm_num) (by linarith)
  have bnd1 : ((772/100-1/2)*(219/1000):ℝ)≤(k-1/2)*(1-c) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have bnd2 : ((772/100-1/2)*(934/1000):ℝ)≤(k-1/2)*(2-b-c) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have E1 : B1 k a b c-B1 k 0 b c=
      a*(1-2*k*((c-b)/(b+c))+4*k*(b/(a+c))+(k-1/2)*(1-c)) := by
    unfold B1 low equalFrontierHigh
    simp only [zero_add,mul_zero,zero_div,sub_zero]
    field_simp [p.ne',q.ne',q0.ne']
    <;> ring
  have E2 : B2 k a b c-B2 k 0 b c=
      a*(1-2*k*((c-b)/(b+c))+(k-1/2)*(2-b-c)) := by
    unfold B2 low equalFrontierHigh
    simp only [zero_add,mul_zero,zero_div,sub_zero]
    field_simp [p.ne']
    <;> ring
  constructor
  · have h : a*(1/5:ℝ) ≤ a*(1-2*k*((c-b)/(b+c))+4*k*(b/(a+c))+(k-1/2)*(1-c)) :=
      mul_le_mul_of_nonneg_left (by linarith only [d,e2,bnd1]) a0
    rw [←E1] at h
    linarith only [h]
  · have h : a*(1/5:ℝ) ≤ a*(1-2*k*((c-b)/(b+c))+(k-1/2)*(2-b-c)) :=
      mul_le_mul_of_nonneg_left (by linarith only [d,bnd2]) a0
    rw [←E2] at h
    linarith only [h]


private lemma B2_lower {a b c : ℝ} (a0 : 0≤a) (a1 : a≤1/100)
    (b0 : 27/100≤b) (b1 : b≤57/200) (c0 : 94/125≤c) (c1 : c≤781/1000) :
    -7*|b-c/(2+c)| ≤ B2 equalFrontierLambda a b c := by
  let k := equalFrontierLambda
  let z := c/(2+c)
  let V := (5*c^2+15*c+12-2*k*c*(3-c))/(2*(c+2))
  have V0 : 0≤V := by
    unfold V
    rw [equal_frontier_boundary_square]
    exact div_nonneg (mul_nonneg (by linarith [equalFrontier_lambda_range.1]) (sq_nonneg _)) (by linarith)
  have E2 : B2 k 0 b c=V+(b-z)*(2+(k+1/2)*(2*c-1)) := by
    unfold B2 low equalFrontierHigh V z
    simp only [zero_add,mul_zero,zero_div,sub_zero]
    field_simp [show b+c≠0 by linarith,show 2+c≠0 by linarith,show c+2≠0 by linarith]
    <;> ring
  have K : 0≤2+(k+1/2)*(2*c-1) := by
    have H := mul_nonneg (show 0≤k+1/2 by dsimp [k]; linarith [equalFrontier_lambda_range.1])
      (show 0≤2*c-1 by linarith)
    linarith
  have K7 : 2+(k+1/2)*(2*c-1)≤7 := by
    have H := mul_le_mul (show k+1/2≤(8221/1000:ℝ) by dsimp [k]; linarith [equalFrontier_lambda_range.2])
      (show 2*c-1≤(562/1000:ℝ) by linarith) (show 0≤2*c-1 by linarith) (by norm_num)
    linarith
  have L : -7*|b-z|≤(b-z)*(2+(k+1/2)*(2*c-1)) := by
    calc
      -7*|b-z| = -|b-z| * 7 := by ring
      _ ≤ -|b-z| *(2+(k+1/2)*(2*c-1)) :=
        mul_le_mul_of_nonpos_left K7 (neg_nonpos.mpr (abs_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_right (neg_abs_le _) K
  have B := (compare_a_quant equalFrontier_lambda_range.1 equalFrontier_lambda_range.2 a0 a1 b0 b1 c0 c1).2
  change B2 k 0 b c+a/5≤B2 k a b c at B
  change -7*|b-z|≤B2 k a b c
  linarith only [B,E2,L,V0,a0]

theorem equal_local_middle_cold_margin {n m t : ℕ} (X : Law n) (Y : Law m) (Z : Law t)
    (mx : mu X=1) (my : mu Y=1) (mz : mu Z=1)
    {a b c : ℝ} (ha : stop X 1=1+a) (hb : stop Y 1=1+b) (hc : stop Z 1=1+c)
    (a0 : 0≤a) (a1 : a≤1/100) (b0 : 27/100≤b) (b1 : b≤57/200)
    (c0 : 94/125≤c) (c1 : c≤781/1000) :
    ((a+c)/2+equalFrontierLambda*(c-a))*coldMean Y+shoulderShortfall Y (1+(a+c)/2) ≤
      equalUnitGap X Y Z+7*|b-c/(2+c)| := by
  let k := equalFrontierLambda
  let K := 4*k
  have K0 : 0≤K := by dsimp [K,k]; linarith [equalFrontier_lambda_range.1]
  have A := equalStageEnvelope_le X mx (show 1≤1+b by linarith) (show 1+b≤1+c by linarith) K0
  have C := equalStageEnvelope_le Z mz (show 1≤1+a by linarith) (show 1+a≤1+b by linarith) K0
  have B := stage_unit_equal_mean_second_low_cold Y my (show 1≤1+a by linarith) (show 1+a≤1+c by linarith) K0
  rw [ha,show 1+a-1=a by ring] at A
  rw [hc,show 1+c-1=c by ring] at C
  rw [hb,show 1+b-1=b by ring] at B
  have AA := (low_le_env (k:=k) (e:=a) (l:=b) (u:=c) (by linarith)).trans A
  have CC := (high_le_env k c a b).trans C
  have BB : equalFrontierHigh k b a c+((a+c)/2+k*(c-a))*coldMean Y+shoulderShortfall Y (1+(a+c)/2) ≤
    stop Y ((1+a+(1+c))/2)-K*((stop Y (1+a)+stop Y (1+c))/2-stop Y ((1+a+(1+c))/2)) := by
    convert B using 1
    unfold equalFrontierHigh K
    ring
  have LL := B2_lower a0 a1 b0 b1 c0 c1
  unfold B2 at LL
  unfold equalUnitGap hF rF avgF pairF
  simp only [stop_zero_eq,mx,my,mz,ha,hb,hc]
  rw [show (1+c+(1+a))/2=(1+a+(1+c))/2 by ring]
  dsimp only [K,k] at AA BB CC
  linarith only [AA,BB,CC,LL]

#print axioms B2_lower
#print axioms equal_local_middle_cold_margin
end
end OrderValue
