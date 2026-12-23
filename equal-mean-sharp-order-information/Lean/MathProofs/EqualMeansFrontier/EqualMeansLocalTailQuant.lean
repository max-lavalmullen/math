import MathProofs.OrderValueEqualMeansLocal
import MathProofs.EqualMeansFrontier.EqualMeansTailMargin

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

private lemma at_crossing_quant {b c : ℝ} (b0 : 27/100≤b) (c0 : 94/125≤c) (c1 : c≤781/1000) :
    3*(c-equalFrontierC)^2+|b-c/(2+c)| ≤ max (B1 equalFrontierLambda 0 b c) (B2 equalFrontierLambda 0 b c) := by
  let k := equalFrontierLambda
  let z := c/(2+c)
  let V := (5*c^2+15*c+12-2*k*c*(3-c))/(2*(c+2))
  have cpos : 0<c := by linarith
  have bz : 0<z := div_pos cpos (by linarith)
  have V0 : 3*(c-equalFrontierC)^2 ≤ V := by
    unfold V
    rw [equal_frontier_boundary_square]
    apply (le_div_iff₀ (by linarith)).2
    have H : 3*(2*(c+2)) ≤ 5+2*k := by linarith [equalFrontier_lambda_range.1]
    nlinarith only [mul_le_mul_of_nonneg_right H (sq_nonneg (c-equalFrontierC))]
  have E1 : B1 k 0 b c=V+(b-z)*(1-2*k-(k+1/2)*(1-c)) := by
    unfold B1 low equalFrontierHigh V z
    simp only [zero_add,mul_zero,zero_div,sub_zero]
    field_simp [show b+c≠0 by linarith,show c≠0 by linarith,show 2+c≠0 by linarith,show c+2≠0 by linarith]
    <;> ring
  have E2 : B2 k 0 b c=V+(b-z)*(2+(k+1/2)*(2*c-1)) := by
    unfold B2 low equalFrontierHigh V z
    simp only [zero_add,mul_zero,zero_div,sub_zero]
    field_simp [show b+c≠0 by linarith,show 2+c≠0 by linarith,show c+2≠0 by linarith]
    <;> ring
  have k0 : 772/100≤k := equalFrontier_lambda_range.1
  by_cases h : b≤z
  · apply le_trans _ (le_max_left _ _)
    change 3*(c-equalFrontierC)^2+|b-z|≤B1 k 0 b c
    rw [E1,abs_of_nonpos (sub_nonpos.mpr h)]
    have coef : 1-2*k-(k+1/2)*(1-c) ≤ -1 := by
      linarith [mul_nonneg (show 0≤k+1/2 by linarith) (show 0≤1-c by linarith)]
    have H := mul_le_mul_of_nonpos_left coef (sub_nonpos.mpr h)
    linarith only [V0,H]
  · apply le_trans _ (le_max_right _ _)
    change 3*(c-equalFrontierC)^2+|b-z|≤B2 k 0 b c
    rw [E2,abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
    have coef : 1 ≤ 2+(k+1/2)*(2*c-1) := by
      linarith [mul_nonneg (show 0≤k+1/2 by linarith) (show 0≤2*c-1 by linarith)]
    have H := mul_le_mul_of_nonneg_left coef (sub_nonneg.mpr (le_of_not_ge h))
    linarith only [V0,H]

/-- Analytic closure in the rectangle containing the candidate equal-mean
extremum. A separate global exclusion certificate is required. -/
theorem equal_frontier_local_quantitative {a b c : ℝ}
    (a0 : 0≤a) (a1 : a≤1/100) (b0 : 27/100≤b) (b1 : b≤57/200)
    (c0 : 94/125≤c) (c1 : c≤781/1000) :
    a/5+|b-c/(2+c)|+3*(c-equalFrontierC)^2 ≤ equalStageEnvelope (4*equalFrontierLambda) a (1+b) (1+c)+
      equalStageEnvelope (4*equalFrontierLambda) b (1+a) (1+c)+
      equalStageEnvelope (4*equalFrontierLambda) c (1+a) (1+b) := by
  have ⟨A,B⟩  := compare_a_quant equalFrontier_lambda_range.1 equalFrontier_lambda_range.2 a0 a1 b0 b1 c0 c1
  have h  := at_crossing_quant b0 c0 c1
  have hb := low_le_env (k:=equalFrontierLambda) (e:=a) (l:=b) (u:=c) (by linarith)
  have h1 := low_le_env (k:=equalFrontierLambda) (e:=b) (l:=a) (u:=c) (by linarith)
  have h2 := high_le_env equalFrontierLambda b a c
  have hc := high_le_env equalFrontierLambda c a b
  have U₁ : B1 equalFrontierLambda 0 b c+a/5 ≤
      equalStageEnvelope (4*equalFrontierLambda) a (1+b) (1+c)+
      equalStageEnvelope (4*equalFrontierLambda) b (1+a) (1+c)+
      equalStageEnvelope (4*equalFrontierLambda) c (1+a) (1+b) := by
    unfold B1 at A ⊢
    linarith
  have U₂ : B2 equalFrontierLambda 0 b c+a/5 ≤
      equalStageEnvelope (4*equalFrontierLambda) a (1+b) (1+c)+
      equalStageEnvelope (4*equalFrontierLambda) b (1+a) (1+c)+
      equalStageEnvelope (4*equalFrontierLambda) c (1+a) (1+b) := by
    unfold B2 at B ⊢
    linarith
  rcases le_total (B1 equalFrontierLambda 0 b c) (B2 equalFrontierLambda 0 b c) with H|H
  · rw [max_eq_right H] at h
    linarith only [h,U₂]
  · rw [max_eq_left H] at h
    linarith only [h,U₁]


/-- In the critical equal-mean rectangle, the payoff gap controls both
the first-stage deviations and the probability of a genuine high tail. -/
theorem equal_frontier_local_finite_margin {n m t : ℕ} (X : Law n) (Y : Law m) (Z : Law t)
    (mx : mu X=1) (my : mu Y=1) (mz : mu Z=1)
    {a b c : ℝ} (ha : stop X 1=1+a) (hb : stop Y 1=1+b) (hc : stop Z 1=1+c)
    (a0 : 0≤a) (a1 : a≤1/100) (b0 : 27/100≤b) (b1 : b≤57/200)
    (c0 : 94/125≤c) (c1 : c≤781/1000) :
    a/5+|b-c/(2+c)|+3*(c-equalFrontierC)^2+
      equalFrontierLambda*(b-a)*tailProbability Z (1+b) ≤
      3*((4*equalFrontierLambda+1)*hF (stop X) (stop Y) (stop Z)-
        4*equalFrontierLambda*rF (stop X) (stop Y) (stop Z)) := by
  let k := equalFrontierLambda
  let K := 4*k
  have K0 : 0≤K := by dsimp [K,k]; linarith [equalFrontier_lambda_range.1]
  have Arow := equalStageEnvelope_le X mx (show 1≤1+b by linarith) (show 1+b≤1+c by linarith) K0
  have Brow := equalStageEnvelope_le Y my (show 1≤1+a by linarith) (show 1+a≤1+c by linarith) K0
  have Crow := stage_unit_equal_mean_second_tail Z mz (show 1≤1+a by linarith) (show 1+a≤1+b by linarith) K0
  rw [ha,show 1+a-1=a by ring] at Arow
  rw [hb,show 1+b-1=b by ring] at Brow
  rw [hc,show 1+c-1=c by ring] at Crow
  have Cf : equalFrontierHigh k c a b+k*(b-a)*tailProbability Z (1+b) ≤
      stop Z ((1+a+(1+b))/2)-K*((stop Z (1+a)+stop Z (1+b))/2-stop Z ((1+a+(1+b))/2)) := by
    convert Crow using 1
    unfold equalFrontierHigh K
    ring
  have Lx := (low_le_env (k:=k) (e:=a) (l:=b) (u:=c) (by linarith)).trans Arow
  have Ly := (low_le_env (k:=k) (e:=b) (l:=a) (u:=c) (by linarith)).trans Brow
  have Hy := (high_le_env k b a c).trans Brow
  have ⟨A,B⟩ := compare_a_quant equalFrontier_lambda_range.1 equalFrontier_lambda_range.2 a0 a1 b0 b1 c0 c1
  have h := at_crossing_quant b0 c0 c1
  have J : a/5+|b-c/(2+c)|+3*(c-equalFrontierC)^2+
      k*(b-a)*tailProbability Z (1+b) ≤
      (stop X ((1+b+(1+c))/2)-K*((stop X (1+b)+stop X (1+c))/2-stop X ((1+b+(1+c))/2)))+
      (stop Y ((1+a+(1+c))/2)-K*((stop Y (1+a)+stop Y (1+c))/2-stop Y ((1+a+(1+c))/2)))+
      (stop Z ((1+a+(1+b))/2)-K*((stop Z (1+a)+stop Z (1+b))/2-stop Z ((1+a+(1+b))/2))) := by
    rcases le_total (B1 k 0 b c) (B2 k 0 b c) with H|H
    · change 3*(c-equalFrontierC)^2+|b-c/(2+c)|≤max (B1 k 0 b c) (B2 k 0 b c) at h
      rw [max_eq_right H] at h
      change B2 k 0 b c+a/5≤B2 k a b c at B
      unfold B2 at h B
      linarith only [h,B,Lx,Hy,Cf]
    · change 3*(c-equalFrontierC)^2+|b-c/(2+c)|≤max (B1 k 0 b c) (B2 k 0 b c) at h
      rw [max_eq_left H] at h
      change B1 k 0 b c+a/5≤B1 k a b c at A
      unfold B1 at h A
      linarith only [h,A,Lx,Ly,Cf]
  unfold hF rF avgF pairF
  simp only [stop_zero_eq,mx,my,mz,ha,hb,hc]
  rw [show (1+c+(1+a))/2=(1+a+(1+c))/2 by ring]
  dsimp only [K,k] at J
  linarith only [J]


#print axioms equal_frontier_local_quantitative
#print axioms equal_frontier_local_finite_margin
end
end OrderValue
