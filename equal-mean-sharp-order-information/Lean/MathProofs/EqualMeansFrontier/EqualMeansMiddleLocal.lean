import MathProofs.EqualMeansFrontier.EqualMeansMiddleTest
namespace OrderValue
noncomputable section

theorem equal_near_optimal_middle (cover : EqualMeanClassifies)
    {n m t : ℕ} (X : Law n) (Y : Law m) (Z : Law t)
    (mx : mu X=1) (my : mu Y=1) (mz : mu Z=1)
    {a b c ε : ℝ} (ha : stop X 1=1+a) (hb : stop Y 1=1+b) (hc : stop Z 1=1+c)
    (ab : a≤b) (bc : b≤c) (eps0 : 0≤ε)
    (hε : equalUnitGap X Y Z ≤ ε) (hs : ε<equalFrontierOutsideMargin) :
    ∀ f : ℝ → ℝ, (∀ x y, |f x-f y|≤|x-y|) →
    |lawTest Y f-(equalFrontierC/(2+equalFrontierC)*f 0+(1-equalFrontierC/(2+equalFrontierC))*f (1+equalFrontierC/2))|
      ≤ 35*ε+6*Real.sqrt (ε/3) := by
  intro f hf
  obtain ⟨a0,box⟩ := equal_near_optimal_localize cover X Y Z mx my mz ha hb hc ab bc (hε.trans_lt hs)
  have ⟨aa,bb,cc,pp,_⟩ := equal_near_optimal_escape cover X Y Z mx my mz ha hb hc ab bc (R:=2) (by norm_num) hε hs
  have H := equal_local_middle_cold_margin X Y Z mx my mz ha hb hc a0 box.1 box.2.1 box.2.2.1 box.2.2.2.1 box.2.2.2.2
  let m := 1+(a+c)/2
  have m1 : 1≤m := by dsimp [m]; linarith only [a0,ab,bc]
  have m2 : m≤2 := by dsimp [m]; linarith only [box.1,box.2.2.2.2]
  have cost : 4≤(a+c)/2+equalFrontierLambda*(c-a) := by
    have H := mul_le_mul equalFrontier_lambda_range.1
      (show (74/100:ℝ)≤c-a by linarith only [box.1,box.2.2.2.1])
      (by norm_num : (0:ℝ)≤74/100) (by linarith [equalFrontier_lambda_range.1] : 0≤equalFrontierLambda)
    linarith only [H,a0,ab,bc]
  have C0 := coldMean_nonneg Y
  have S0 := shoulderShortfall_nonneg Y m
  have Q := mul_le_mul_of_nonneg_right cost C0
  change ((a+c)/2+equalFrontierLambda*(c-a))*coldMean Y+shoulderShortfall Y m≤_ at H
  have cold : coldMean Y≤2*ε := by linarith only [H,Q,hε,bb,S0]
  have short : shoulderShortfall Y m≤8*ε := by linarith only [H,Q,hε,bb,C0]
  let cstar := equalFrontierC
  let bstar := cstar/(2+cstar)
  let mstar := 1+cstar/2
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
  have dm : |m-mstar|≤5*ε/2+Real.sqrt (ε/3)/2 := by
    calc
      _=|(a+(c-cstar))/2| := by dsimp [m,mstar]; congr 1 <;> ring
      _=|a+(c-cstar)|/2 := by rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      _≤(|a|+|c-cstar|)/2 := div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
      _≤_ := by rw [abs_of_nonneg a0]; linarith only [aa,dc]

  have b0 : 0≤b := a0.trans ab
  have b1 : b≤1 := by linarith only [box.2.2.1]
  have mb0 : 0≤mstar := by dsimp [mstar]; positivity
  have mb2 : mstar≤2 := by dsimp [mstar]; linarith only [cs1]
  have identity : mstar*(1-bstar)=1 := by
    dsimp [mstar,bstar]
    field_simp [show 2+cstar≠0 by linarith only [cs0]]
    <;> ring
  have E : 1-m*(1-b)=(mstar-m)*(1-b)+mstar*(b-bstar) := by linear_combination -identity
  have M₁ : (mstar-m)*(1-b)≤5*ε/2+Real.sqrt (ε/3)/2 := by
    have Q : mstar-m≤5*ε/2+Real.sqrt (ε/3)/2 := by rw [abs_le] at dm; linarith only [dm.1]
    exact (mul_le_mul_of_nonneg_right Q (sub_nonneg.mpr b1)).trans
      (mul_le_of_le_one_right (by positivity) (by linarith only [b0]))
  have M₂ : mstar*(b-bstar)≤2*(ε+Real.sqrt (ε/3)) := by
    have Q := (le_abs_self (b-bstar)).trans db
    exact (mul_le_mul_of_nonneg_left Q mb0).trans (mul_le_mul_of_nonneg_right mb2 (by positivity))
  have A := unit_middle_test Y my (show 0≤m by linarith only [m1]) f hf
  rw [hb,show 1+b-1=b by ring,show 2-(1+b)=1-b by ring] at A
  have CP : 2*m*coldMean Y≤8*ε := by
    have H := mul_le_mul_of_nonneg_right m2 C0
    linarith only [H,cold]
  have B : |b*f 0+(1-b)*f m-(bstar*f 0+(1-bstar)*f mstar)|≤2*|b-bstar|+|m-mstar| := by
    have E : b*f 0+(1-b)*f m-(bstar*f 0+(1-bstar)*f mstar)=
        (b-bstar)*(f 0-f mstar)+(1-b)*(f m-f mstar) := by ring
    rw [E]
    have F : |f 0-f mstar|≤2 := by
      have H := hf 0 mstar
      rw [zero_sub,abs_neg,abs_of_nonneg mb0] at H
      exact H.trans mb2
    calc
      _ ≤ |(b-bstar)*(f 0-f mstar)|+|(1-b)*(f m-f mstar)| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr b1)]
        have G := mul_le_mul_of_nonneg_left F (abs_nonneg (b-bstar))
        have I := (mul_le_mul_of_nonneg_left (hf m mstar) (sub_nonneg.mpr b1)).trans
          (mul_le_of_le_one_left (abs_nonneg (m-mstar)) (by linarith only [b0]))
        linarith only [G,I]
  change |lawTest Y f-(bstar*f 0+(1-bstar)*f mstar)|≤_
  calc
    _ = |(lawTest Y f-(b*f 0+(1-b)*f m))+(b*f 0+(1-b)*f m-(bstar*f 0+(1-bstar)*f mstar))| := by congr 1 <;> ring
    _ ≤ |lawTest Y f-(b*f 0+(1-b)*f m)|+|b*f 0+(1-b)*f m-(bstar*f 0+(1-bstar)*f mstar)| := abs_add_le _ _
    _ ≤ _ := by linarith only [A,B,E,M₁,M₂,CP,short,db,dm,eps0,sqrt0]

#print axioms equal_near_optimal_middle
end
end OrderValue
