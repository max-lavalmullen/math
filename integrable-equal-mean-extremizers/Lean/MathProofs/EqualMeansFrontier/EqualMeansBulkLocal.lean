import MathProofs.EqualMeansFrontier.EqualMeansBulkTest
namespace OrderValue
noncomputable section
theorem equal_near_optimal_bulk (cover : EqualMeanClassifies)
    {n m t : ℕ} (X : Law n) (Y : Law m) (Z : Law t)
    (mx : mu X=1) (my : mu Y=1) (mz : mu Z=1)
    {a b c ε : ℝ} (ha : stop X 1=1+a) (hb : stop Y 1=1+b) (hc : stop Z 1=1+c)
    (ab : a≤b) (bc : b≤c) (eps0 : 0≤ε)
    (hε : equalUnitGap X Y Z ≤ ε) (hs : ε<equalFrontierOutsideMargin) :
    ∀ f : ℝ → ℝ, (∀ x y, |f x-f y|≤|x-y|) → (∀ x, |f x|≤1) →
    |lawTest Z f-(equalFrontierC*f 0+(1-equalFrontierC)*f (1+equalFrontierC/(2+equalFrontierC)/2))|
      ≤ 7*ε+3*Real.sqrt (ε/3) := by
  intro f hf bounded
  obtain ⟨a0,box⟩ := equal_near_optimal_localize cover X Y Z mx my mz ha hb hc ab bc (hε.trans_lt hs)
  have ⟨aa,bb,cc,pp,_⟩ := equal_near_optimal_escape cover X Y Z mx my mz ha hb hc ab bc (R:=2) (by norm_num) hε hs
  have H := (equal_local_unit_cold_margin X Y Z mx my mz ha hb hc a0 box.1 box.2.1 box.2.2.1 box.2.2.2.1 box.2.2.2.2).trans hε
  let m := 1+(a+b)/2
  have m1 : 1≤m := by dsimp [m]; linarith only [a0,ab]
  have m2 : m≤2 := by dsimp [m]; linarith only [box.1,box.2.2.1]
  have cost : 2≤(a+b)/2+equalFrontierLambda*(b-a) := by
    have H := mul_le_mul equalFrontier_lambda_range.1
      (show (26/100:ℝ)≤b-a by linarith only [box.1,box.2.1])
      (by norm_num : (0:ℝ)≤26/100) (by linarith [equalFrontier_lambda_range.1] : 0≤equalFrontierLambda)
    linarith only [H,a0,ab]
  have C0 := coldMean_nonneg Z
  have S0 := shoulderShortfall_nonneg Z m
  have Q := mul_le_mul_of_nonneg_right cost C0
  have cold : coldMean Z≤ε/2 := by
    change a/5+|b-c/(2+c)|+3*(c-equalFrontierC)^2+
      ((a+b)/2+equalFrontierLambda*(b-a))*coldMean Z+shoulderShortfall Z m≤ε at H
    linarith only [H,Q,a0,abs_nonneg (b-c/(2+c)),sq_nonneg (c-equalFrontierC),S0]
  have short : shoulderShortfall Z m≤ε := by
    linarith only [H,Q,C0,a0,abs_nonneg (b-c/(2+c)),sq_nonneg (c-equalFrontierC)]
  have O := (equal_local_unit_overshoot_margin X Y Z mx my mz ha hb hc a0 box.1 box.2.1 box.2.2.1 box.2.2.2.1 box.2.2.2.2).trans hε
  let S := boundedShoulderOvershoot Z m (1+b)
  have S0 : 0≤S := boundedShoulderOvershoot_nonneg Z _ _
  have K : 14≤2*equalFrontierLambda := by linarith [equalFrontier_lambda_range.1]
  have OS : S≤ε/14 := by
    have M := mul_le_mul_of_nonneg_right K S0
    change a/5+|b-c/(2+c)|+3*(c-equalFrontierC)^2+2*equalFrontierLambda*S≤ε at O
    linarith only [O,M,a0,abs_nonneg (b-c/(2+c)),sq_nonneg (c-equalFrontierC)]
  let cstar := equalFrontierC
  let bstar := cstar/(2+cstar)
  let mstar := 1+bstar/2
  have cs0 : 0≤cstar := by dsimp [cstar]; linarith [equalFrontier_c_range.1]
  have cs1 : cstar≤1 := by dsimp [cstar]; linarith [equalFrontier_c_range.2]
  have c0 : 0≤c := a0.trans (ab.trans bc)
  have c1 : c≤1 := by linarith only [box.2.2.2.2]
  have sqrt0 : 0≤Real.sqrt (ε/3) := Real.sqrt_nonneg _
  have dc : |c-cstar|≤Real.sqrt (ε/3) := by
    have SQ := Real.sq_sqrt (show 0≤ε/3 by positivity)
    by_contra! h
    have Q := sq_lt_sq' (show -|c-cstar|<Real.sqrt (ε/3) by linarith [abs_nonneg (c-cstar)]) h
    rw [sq_abs] at Q
    change 3*(c-cstar)^2≤ε at cc
    linarith only [Q,SQ,cc]
  have db : |b-bstar|≤ε+Real.sqrt (ε/3) := by
    calc
      _ = |(b-c/(2+c))+(c/(2+c)-bstar)| := by congr 1 <;> ring
      _ ≤ |b-c/(2+c)|+|c/(2+c)-bstar| := abs_add_le _ _
      _ ≤ ε+Real.sqrt (ε/3) := add_le_add bb ((equal_boundary_b_lipschitz c0 cs0).trans dc)
  have dm : |m-mstar|≤3*ε+Real.sqrt (ε/3)/2 := by
    calc
      _=|(a+(b-bstar))/2| := by dsimp [m,mstar]; congr 1 <;> ring
      _=|a+(b-bstar)|/2 := by rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      _≤(|a|+|b-bstar|)/2 := div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
      _≤_ := by rw [abs_of_nonneg a0]; linarith only [aa,db]
  have A := law_test_shoulder Z mz m1 (show m≤1+b by dsimp [m]; linarith only [ab]) f hf bounded
  rw [hc,show 1+c-1=c by ring,show 2-(1+c)=1-c by ring] at A
  have B : |c*f 0+(1-c)*f m-(cstar*f 0+(1-cstar)*f mstar)|≤
      2*|c-cstar|+|m-mstar| := by
    have E : c*f 0+(1-c)*f m-(cstar*f 0+(1-cstar)*f mstar)=
        (c-cstar)*(f 0-f mstar)+(1-c)*(f m-f mstar) := by ring
    rw [E]
    have F : |f 0-f mstar|≤2 := by
      have H := abs_sub_le (f 0) (0:ℝ) (f mstar)
      rw [sub_zero,zero_sub,abs_neg] at H
      linarith only [H,bounded 0,bounded mstar]
    calc
      _ ≤ |(c-cstar)*(f 0-f mstar)|+|(1-c)*(f m-f mstar)| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr c1)]
        have G := mul_le_mul_of_nonneg_left F (abs_nonneg (c-cstar))
        have I := (mul_le_mul_of_nonneg_left (hf m mstar) (sub_nonneg.mpr c1)).trans
          (mul_le_of_le_one_left (abs_nonneg (m-mstar)) (by linarith only [c0]))
        linarith only [G,I]
  change |lawTest Z f-(cstar*f 0+(1-cstar)*f mstar)|≤_
  calc
    _ = |(lawTest Z f-(c*f 0+(1-c)*f m))+(c*f 0+(1-c)*f m-(cstar*f 0+(1-cstar)*f mstar))| := by congr 1 <;> ring
    _ ≤ |lawTest Z f-(c*f 0+(1-c)*f m)|+|c*f 0+(1-c)*f m-(cstar*f 0+(1-cstar)*f mstar)| := abs_add_le _ _
    _ ≤ _ := by
      change |lawTest Z f-(c*f 0+(1-c)*f m)|≤3*coldMean Z+shoulderShortfall Z m+S+2*tailProbability Z (1+b) at A
      linarith only [A,B,cold,short,OS,pp,dc,dm,eps0,sqrt0]

#print axioms equal_near_optimal_bulk
end
end OrderValue
