import MathProofs.EqualMeansFrontier.EqualMeansSharpEscapeRate
import MathProofs.EqualMeansFrontier.EqualMeansColdLocal
import MathProofs.EqualMeansFrontier.EqualMeansShoulderUpper
namespace OrderValue
noncomputable section
theorem equal_near_optimal_sharp_escape_upper (cover : EqualMeanClassifies)
    {n m t : ℕ} (X : Law n) (Y : Law m) (Z : Law t)
    (mx : mu X=1) (my : mu Y=1) (mz : mu Z=1)
    {a b c ε R : ℝ} (ha : stop X 1=1+a) (hb : stop Y 1=1+b) (hc : stop Z 1=1+c)
    (ab : a≤b) (bc : b≤c) (R2 : 2≤R) (eps0 : 0≤ε)
    (hε : equalUnitGap X Y Z ≤ ε) (hs : ε<equalFrontierOutsideMargin) :
    tailMeanAbove Z R≤equalSharpEscapeMass+6*ε+3*Real.sqrt (ε/3) := by
  obtain ⟨a0,box⟩ := equal_near_optimal_localize cover X Y Z mx my mz ha hb hc ab bc (hε.trans_lt hs)
  have ⟨aa,bb,cc,pp,_⟩ := equal_near_optimal_escape cover X Y Z mx my mz ha hb hc ab bc (by linarith : 0≤R) hε hs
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
  have tail := shoulder_escape_mean_upper Z (u:=1+b) m1 (by linarith only [a0,ab]) mz
  rw [hc,show 2-(1+c)=1-c by ring] at tail
  have shift := tailMeanAbove_antitone Z (show 1+b≤R by linarith only [box.2.2.1,R2])
  have M := mul_le_mul (show m≤2 from m2) (show coldMean Z+tailProbability Z (1+b)≤ε by linarith only [cold,pp])
    (add_nonneg C0 (tailProbability_nonneg Z _)) (by norm_num : (0:ℝ)≤2)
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
  have mb0 : 0≤mstar := by dsimp [mstar,bstar]; positivity
  have mb2 : mstar≤2 := by
    dsimp [mstar,bstar]
    have H := (div_le_one (by linarith : 0<2+cstar)).mpr (by linarith : cstar≤2+cstar)
    linarith
  have E : mstar*(1-cstar)-m*(1-c)=(mstar-m)*(1-c)+mstar*(c-cstar) := by ring
  have M₁ : (mstar-m)*(1-c)≤3*ε+Real.sqrt (ε/3)/2 := by
    have Q : mstar-m≤3*ε+Real.sqrt (ε/3)/2 := by rw [abs_le] at dm; linarith only [dm.1]
    exact (mul_le_mul_of_nonneg_right Q (sub_nonneg.mpr c1)).trans
      (mul_le_of_le_one_right (by positivity) (by linarith))
  have M₂ : mstar*(c-cstar)≤2*Real.sqrt (ε/3) := by
    have Q := (le_abs_self (c-cstar)).trans dc
    exact (mul_le_mul_of_nonneg_left Q mb0).trans (mul_le_mul_of_nonneg_right mb2 sqrt0)
  have mass : equalSharpEscapeMass=1-mstar*(1-cstar) := rfl
  rw [mass]
  linarith only [tail,shift,M,short,M₁,M₂,E,eps0,sqrt0]

#print axioms equal_near_optimal_sharp_escape_upper
end
end OrderValue
