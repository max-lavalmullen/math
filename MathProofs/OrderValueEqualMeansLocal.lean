import MathProofs.OrderValueEqualMeansBoundary

namespace OrderValue
noncomputable section
set_option maxHeartbeats 900000

private def low (k e l u : ℝ) : ℝ := 1+(l+u)/2-2*k*(u-l)*e/(l+u)
def equalFrontierHigh (k e l u : ℝ) : ℝ :=
  1+(l+u)/2+e-((l+u)/2+k*(u-l))*(1-e)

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

private lemma compare_a {k a b c : ℝ}
    (ka : 772/100≤k) (kb : k≤7721/1000)
    (a0 : 0≤a) (a1 : a≤1/100) (b0 : 27/100≤b) (b1 : b≤57/200)
    (c0 : 94/125≤c) (c1 : c≤781/1000) :
    B1 k 0 b c≤B1 k a b c ∧ B2 k 0 b c≤B2 k a b c := by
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
  · apply sub_nonneg.mp
    rw [E1]
    exact mul_nonneg a0 (by linarith only [d,e2,bnd1])
  · apply sub_nonneg.mp
    rw [E2]
    exact mul_nonneg a0 (by linarith only [d,bnd2])

private lemma at_crossing {b c : ℝ} (b0 : 27/100≤b) (c0 : 94/125≤c) (c1 : c≤781/1000) :
    0≤max (B1 equalFrontierLambda 0 b c) (B2 equalFrontierLambda 0 b c) := by
  let k := equalFrontierLambda
  let z := c/(2+c)
  let V := (5*c^2+15*c+12-2*k*c*(3-c))/(2*(c+2))
  have cpos : 0<c := by linarith
  have bz : 0<z := div_pos cpos (by linarith)
  have V0 : 0≤V := div_nonneg (equal_frontier_boundary_nonneg c) (by linarith)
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
    change 0≤B1 k 0 b c
    rw [E1]
    exact add_nonneg V0 (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
      (by linarith [mul_nonneg (show 0≤k+1/2 by linarith) (show 0≤1-c by linarith)]))
  · apply le_trans _ (le_max_right _ _)
    change 0≤B2 k 0 b c
    rw [E2]
    exact add_nonneg V0 (mul_nonneg (sub_nonneg.mpr (le_of_not_ge h))
      (by linarith [mul_nonneg (show 0≤k+1/2 by linarith) (show 0≤2*c-1 by linarith)]))

/-- Analytic closure in the rectangle containing the candidate equal-mean
extremum. A separate global exclusion certificate is required. -/
theorem equal_frontier_local {a b c : ℝ}
    (a0 : 0≤a) (a1 : a≤1/100) (b0 : 27/100≤b) (b1 : b≤57/200)
    (c0 : 94/125≤c) (c1 : c≤781/1000) :
    0≤equalStageEnvelope (4*equalFrontierLambda) a (1+b) (1+c)+
      equalStageEnvelope (4*equalFrontierLambda) b (1+a) (1+c)+
      equalStageEnvelope (4*equalFrontierLambda) c (1+a) (1+b) := by
  have ⟨A,B⟩ := compare_a equalFrontier_lambda_range.1 equalFrontier_lambda_range.2 a0 a1 b0 b1 c0 c1
  have h := at_crossing b0 c0 c1
  have hb := low_le_env (k:=equalFrontierLambda) (e:=a) (l:=b) (u:=c) (by linarith)
  have h1 := low_le_env (k:=equalFrontierLambda) (e:=b) (l:=a) (u:=c) (by linarith)
  have h2 := high_le_env equalFrontierLambda b a c
  have hc := high_le_env equalFrontierLambda c a b
  apply le_trans h
  apply max_le
  · unfold B1 at A ⊢
    linarith
  · unfold B2 at B ⊢
    linarith

def equalFrontierUpper : ℝ := 7720634596564 / 10^12

def eqMidB (x y : ℝ) := x+(1-x)*y
def eqMidC (x y z : ℝ) := eqMidB x y+(1-eqMidB x y)*z

def equalFrontierPoly (j : Fin 4) (k a b c : ℝ) : ℝ :=
  let s := b+c
  let t := a+c
  let A := if j.val < 2 then (1+s/2)*s-2*k*(c-b)*a
    else equalFrontierHigh k a b c*s
  let B := if j.val % 2 = 0 then (1+t/2)*t-2*k*(c-a)*b
    else equalFrontierHigh k b a c*t
  A*t+B*s+equalFrontierHigh k c a b*s*t

def equalFrontierBox (a b c : ℝ) : Prop :=
  a≤1/100 ∧ 27/100≤b ∧ b≤57/200 ∧ 94/125≤c ∧ c≤781/1000

theorem equalFrontier_upper_valid : equalFrontierLambda≤equalFrontierUpper := by
  have sq := Real.sq_sqrt (show (0:ℝ)≤34 by norm_num)
  have q : Real.sqrt 34 ≤ (6*equalFrontierUpper-23)/4 := by
    unfold equalFrontierUpper
    by_contra! H
    have hu : 0≤(6*(7720634596564/10^12:ℝ)-23)/4 := by norm_num
    have hc : ((6*(7720634596564/10^12:ℝ)-23)/4)^2>34 := by norm_num
    exact (not_lt_of_ge (le_of_eq sq))
      (hc.trans_le (pow_le_pow_left₀ hu H.le 2))
  unfold equalFrontierLambda
  linarith

private theorem low_antitone {k K e l u : ℝ} (hk : k≤K) (e0 : 0≤e)
    (d0 : l≤u) (s0 : 0<l+u) : low K e l u≤low k e l u := by
  unfold low
  have t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show 2*k≤2*K by linarith) (sub_nonneg.mpr d0)) e0
  linarith [div_le_div_of_nonneg_right t s0.le]

private theorem high_antitone {k K e l u : ℝ} (hk : k≤K) (e1 : e≤1)
    (d0 : l≤u) : equalFrontierHigh K e l u≤equalFrontierHigh k e l u := by
  unfold equalFrontierHigh
  have t := mul_le_mul_of_nonneg_right
    (add_le_add_left (mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr d0)) ((l+u)/2))
    (sub_nonneg.mpr e1)
  linarith

/-- Soundness interface for a certificate over the ordered cube.
The certificate must give either the local rectangle or a nonnegative
branch of the cleared polynomial at each point. -/
theorem equal_frontier_sorted_of_cover
    (C : ∀ a b c : ℝ, 0≤a → a≤b → b≤c → c≤1 →
      equalFrontierBox a b c ∨ ∃ j : Fin 4, 0≤equalFrontierPoly j equalFrontierUpper a b c)
    {a b c : ℝ} (a0 : 0≤a) (ab : a≤b) (bc : b≤c) (c1 : c≤1) :
      0≤equalStageEnvelope (4*equalFrontierLambda) a (1+b) (1+c)+
        equalStageEnvelope (4*equalFrontierLambda) b (1+a) (1+c)+
        equalStageEnvelope (4*equalFrontierLambda) c (1+a) (1+b) := by
  by_cases c0 : c=0
  · have b0 : b=0 := by linarith
    have aa : a=0 := by linarith
    norm_num [aa,b0,c0,equalStageEnvelope]
  have b0 : 0≤b := a0.trans ab
  have cp : 0<c := lt_of_le_of_ne (b0.trans bc) (Ne.symm c0)
  have sbc : 0<b+c := by linarith
  have sac : 0<a+c := by linarith
  rcases C a b c a0 ab bc c1 with h | ⟨j,h⟩
  · exact equal_frontier_local a0 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  let K := equalFrontierUpper
  have LA := (low_antitone equalFrontier_upper_valid a0 bc sbc).trans (low_le_env sbc)
  have LB := (low_antitone equalFrontier_upper_valid b0 (ab.trans bc) sac).trans (low_le_env sac)
  have HA := (high_antitone equalFrontier_upper_valid (ab.trans (bc.trans c1)) bc).trans (high_le_env _ _ _ _)
  have HB := (high_antitone equalFrontier_upper_valid (bc.trans c1) (ab.trans bc)).trans (high_le_env _ _ _ _)
  have HC := (high_antitone equalFrontier_upper_valid c1 ab).trans (high_le_env _ _ _ _)
  have E (e l u : ℝ) (h0 : 0<l+u) :
      (1+(l+u)/2)*(l+u)-2*K*(u-l)*e=low K e l u*(l+u) := by
    unfold low
    field_simp [h0.ne']
    <;> ring
  unfold equalFrontierPoly at h
  change 0 ≤ (if j.val<2 then _ else _) * _ + (if j.val%2=0 then _ else _) * _ + _ at h
  rw [E a b c sbc,E b a c sac] at h
  by_cases A : j.val<2 <;> by_cases B : j.val%2=0 <;>
    simp only [A,B,if_true,if_false] at h
  · have h' : 0≤(low K a b c+low K b a c+equalFrontierHigh K c a b)*((b+c)*(a+c)) := by
      convert h using 1 <;> ring
    linarith [nonneg_of_mul_nonneg_left h' (mul_pos sbc sac),LA,LB,HC]
  · have h' : 0≤(low K a b c+equalFrontierHigh K b a c+equalFrontierHigh K c a b)*((b+c)*(a+c)) := by
      convert h using 1 <;> ring
    linarith [nonneg_of_mul_nonneg_left h' (mul_pos sbc sac),LA,HB,HC]
  · have h' : 0≤(equalFrontierHigh K a b c+low K b a c+equalFrontierHigh K c a b)*((b+c)*(a+c)) := by
      convert h using 1 <;> ring
    linarith [nonneg_of_mul_nonneg_left h' (mul_pos sbc sac),HA,LB,HC]
  · have h' : 0≤(equalFrontierHigh K a b c+equalFrontierHigh K b a c+equalFrontierHigh K c a b)*((b+c)*(a+c)) := by
      convert h using 1 <;> ring
    linarith [nonneg_of_mul_nonneg_left h' (mul_pos sbc sac),HA,HB,HC]

#print axioms equal_frontier_sorted_of_cover
#print axioms equal_frontier_local
end
end OrderValue
