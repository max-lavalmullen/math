import MathProofs.EqualMeansFrontier.EqualMeansShoulderLocal
import MathProofs.EqualMeansFrontier.EqualMeansShoulderEscape
import MathProofs.EqualMeansFrontier.EqualMeansTailRate
namespace OrderValue
noncomputable section

def equalSharpEscapeMass : ℝ :=
  1-(1+equalFrontierC/(2+equalFrontierC)/2)*(1-equalFrontierC)

theorem equal_sharp_escape_mass_formula :
    equalSharpEscapeMass = 3*equalFrontierC*(1+equalFrontierC)/(2*(2+equalFrontierC)) := by
  unfold equalSharpEscapeMass
  field_simp [show 2+equalFrontierC ≠ 0 by linarith [equalFrontier_c_range.1]]
  <;> ring

theorem equal_sharp_escape_mass_positive : 0<equalSharpEscapeMass := by
  rw [equal_sharp_escape_mass_formula]
  have C : 0<equalFrontierC := by linarith [equalFrontier_c_range.1]
  positivity

theorem equal_boundary_b_lipschitz {c d : ℝ} (hc : 0≤c) (hd : 0≤d) :
    |c/(2+c)-d/(2+d)|≤|c-d| := by
  have C : 0<2+c := by linarith
  have D : 0<2+d := by linarith
  have P := mul_pos C D
  have H : 2≤(2+c)*(2+d) := by nlinarith only [hc,hd,mul_nonneg hc hd]
  rw [show c/(2+c)-d/(2+d)=(c-d)*(2/((2+c)*(2+d))) by
    field_simp [C.ne',D.ne'] <;> ring,abs_mul,abs_of_nonneg (div_nonneg (by norm_num) P.le)]
  exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_iff₀ P).2 (by simpa using H))

/-- The escape mean lower bound matches the limiting mean of the explicit
rare-spike upper-bound family; here it is a modulus for all near-sharp laws. -/
theorem equal_near_optimal_sharp_escape (cover : EqualMeanClassifies)
    {n m t : ℕ} (X : Law n) (Y : Law m) (Z : Law t)
    (mx : mu X=1) (my : mu Y=1) (mz : mu Z=1)
    {a b c ε R : ℝ} (ha : stop X 1=1+a) (hb : stop Y 1=1+b) (hc : stop Z 1=1+c)
    (ab : a≤b) (bc : b≤c) (R0 : 0≤R) (eps0 : 0≤ε)
    (hε : equalUnitGap X Y Z ≤ ε) (hs : ε<equalFrontierOutsideMargin) :
    equalSharpEscapeMass-4*ε-3*Real.sqrt (ε/3)-R*ε/2≤tailMeanAbove Z R := by
  obtain ⟨a0,box⟩ := equal_near_optimal_localize cover X Y Z mx my mz ha hb hc ab bc (hε.trans_lt hs)
  have ⟨aa,bb,cc,pp,_⟩ := equal_near_optimal_escape cover X Y Z mx my mz ha hb hc ab bc R0 hε hs
  have H := (equal_local_unit_overshoot_margin X Y Z mx my mz ha hb hc a0 box.1 box.2.1 box.2.2.1 box.2.2.2.1 box.2.2.2.2).trans hε
  let m := 1+(a+b)/2
  let S := boundedShoulderOvershoot Z m (1+b)
  have S0 : 0≤S := boundedShoulderOvershoot_nonneg Z _ _
  have K : 14≤2*equalFrontierLambda := by linarith [equalFrontier_lambda_range.1]
  have OS : S≤ε/14 := by
    have M := mul_le_mul_of_nonneg_right K S0
    change a/5+|b-c/(2+c)|+3*(c-equalFrontierC)^2+2*equalFrontierLambda*S≤ε at H
    linarith only [H,M,a0,abs_nonneg (b-c/(2+c)),sq_nonneg (c-equalFrontierC)]
  have m1 : 1≤m := by dsimp [m]; linarith only [a0,ab]
  have tail := shoulder_escape_mean Z (u:=1+b) m1 mz
  rw [hc,show 2-(1+c)=1-c by ring] at tail
  have shift := tailMean_shift_lower Z (1+b) R R0
  have prob := mul_le_mul_of_nonneg_left pp R0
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
  have E : m*(1-c)-mstar*(1-cstar)=(m-mstar)*(1-c)+mstar*(cstar-c) := by ring
  have M₁ : (m-mstar)*(1-c)≤3*ε+Real.sqrt (ε/3)/2 :=
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans dm) (sub_nonneg.mpr c1)).trans
      (mul_le_of_le_one_right (by positivity) (by linarith))
  have M₂ : mstar*(cstar-c)≤2*Real.sqrt (ε/3) := by
    have H : cstar-c≤Real.sqrt (ε/3) := by rw [abs_le] at dc; linarith only [dc.1]
    exact (mul_le_mul_of_nonneg_left H mb0).trans (mul_le_mul_of_nonneg_right mb2 sqrt0)
  change equalSharpEscapeMass-4*ε-3*Real.sqrt (ε/3)-R*ε/2≤tailMeanAbove Z R
  have mass : equalSharpEscapeMass=1-mstar*(1-cstar) := rfl
  rw [mass]
  linarith only [OS,tail,shift,prob,M₁,M₂,E,eps0,sqrt0]

#print axioms equal_sharp_escape_mass_formula
#print axioms equal_sharp_escape_mass_positive
#print axioms equal_boundary_b_lipschitz
#print axioms equal_near_optimal_sharp_escape
end
end OrderValue
