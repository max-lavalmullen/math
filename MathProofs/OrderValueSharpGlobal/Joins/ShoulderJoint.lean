import MathProofs.OrderValueSharpGlobal.Core.ShoulderIntegralEscape
import MathProofs.OrderValueSharpGlobal.Core.ShoulderIntegralConcentration
import MathProofs.OrderValueSharpGlobal.Core.ShoulderIntegralTest
namespace SharpIntervals
open OrderValue OrderValueDyadic MeasureTheory Filter Topology
noncomputable section

def ShoulderLip (f : ℝ→ℝ) : Prop := ∀ s t, |f s-f t|≤|s-t|
def ShoulderBound (f : ℝ→ℝ) : Prop := ∀ t, |f t|≤1

/-- An expectation operation that preserves coordinate Lipschitz constants
and unit bounds. Keeping boundedness is essential for the escaping offer. -/
structure ShoulderAvg where
  avg : (ℝ→ℝ)→ℝ
  contract : ∀ (f g : ℝ→ℝ), ShoulderLip f → ShoulderLip g → ∀ r : ℝ,
    (∀ x, |f x-g x|≤r) → |avg f-avg g|≤r
  bounded : ∀ f, ShoulderLip f → ShoulderBound f → |avg f|≤1

def shoulderPointAvg (x : ℝ) : ShoulderAvg where
  avg := fun f => f x
  contract := fun f g _ _ r h => h x
  bounded := fun f _ h => h x

def shoulderBinaryAvg (q a c : ℝ) (q0 : 0≤q) (q1 : q≤1) : ShoulderAvg where
  avg := fun f => (1-q)*f a+q*f c
  contract := by
    intro f g _ _ r h
    have H := abs_add_le ((1-q)*(f a-g a)) (q*(f c-g c))
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr q1),abs_of_nonneg q0] at H
    have A := mul_le_mul_of_nonneg_left (h a) (sub_nonneg.mpr q1)
    have C := mul_le_mul_of_nonneg_left (h c) q0
    rw [show (1-q)*f a+q*f c-((1-q)*g a+q*g c)=(1-q)*(f a-g a)+q*(f c-g c) by ring]
    linarith only [H,A,C,show (1-q)*r+q*r=r by ring]
  bounded := by
    intro f _ h
    have H := abs_add_le ((1-q)*f a) (q*f c)
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr q1),abs_of_nonneg q0] at H
    have A := mul_le_mul_of_nonneg_left (h a) (sub_nonneg.mpr q1)
    have C := mul_le_mul_of_nonneg_left (h c) q0
    linarith only [H,A,C]

def shoulderIntegralAvg {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω→ℝ)
    (hm : Measurable X) (hi : Integrable X P) : ShoulderAvg where
  avg := fun f => ∫ ω,f (X ω) ∂P
  contract := by
    intro f g hf hg r h
    have I := shoulder_lipschitz_test_integrable P hm hi f hf
    have J := shoulder_lipschitz_test_integrable P hm hi g hg
    rw [←integral_sub I J]
    calc
      _ ≤ ∫ ω,|f (X ω)-g (X ω)| ∂P := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (f:=fun ω => f (X ω)-g (X ω)) (μ:=P)
      _ ≤ ∫ _ : Ω,r ∂P := integral_mono (I.sub J).abs (integrable_const r)
        (fun ω => h (X ω))
      _ = r := by simp [measureReal_def]
  bounded := by
    intro f hf b
    have I := shoulder_lipschitz_test_integrable P hm hi f hf
    calc
      _ ≤ ∫ ω,|f (X ω)| ∂P := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (f:=fun ω => f (X ω)) (μ:=P)
      _ ≤ ∫ _ : Ω,(1:ℝ) ∂P := integral_mono I.abs (integrable_const _) (fun ω => b (X ω))
      _ = 1 := by simp [measureReal_def]

theorem ShoulderAvg.coordinate (A : ShoulderAvg) (f : ℝ→ℝ→ℝ)
    (hx : ∀ s t y, |f s y-f t y|≤|s-t|)
    (hy : ∀ x, ShoulderLip (f x)) : ShoulderLip (fun x => A.avg (f x)) :=
  fun s t => A.contract (f s) (f t) (hy s) (hy t) _ (hx s t)

def shoulderJointAverage (A B C : ShoulderAvg) (f : ℝ→ℝ→ℝ→ℝ) : ℝ :=
  A.avg (fun x => B.avg (fun y => C.avg (f x y)))

/-- Coordinate telescoping, using only bounded one-Lipschitz marginal
tests (so that the small offer need not converge in first moment). -/
theorem shoulder_joint_approx (A B C A' B' C' : ShoulderAvg) (f : ℝ→ℝ→ℝ→ℝ)
    {e₁ e₂ e₃ : ℝ}
    (a : ∀ g, ShoulderLip g → ShoulderBound g → |A.avg g-A'.avg g|≤e₁)
    (b : ∀ g, ShoulderLip g → ShoulderBound g → |B.avg g-B'.avg g|≤e₂)
    (c : ∀ g, ShoulderLip g → ShoulderBound g → |C.avg g-C'.avg g|≤e₃)
    (hx : ∀ s t y z, |f s y z-f t y z|≤|s-t|)
    (hy : ∀ x s t z, |f x s z-f x t z|≤|s-t|)
    (hz : ∀ x y s t, |f x y s-f x y t|≤|s-t|)
    (hb : ∀ x y z, |f x y z|≤1) :
    |shoulderJointAverage A B C f-shoulderJointAverage A' B' C' f|≤e₁+e₂+e₃ := by
  let F (c : ShoulderAvg) (x y : ℝ) := c.avg (f x y)
  let G (b c : ShoulderAvg) (x : ℝ) := b.avg (F c x)
  have FX (c : ShoulderAvg) (s t y : ℝ) : |F c s y-F c t y|≤|s-t| :=
    c.contract _ _ (hz s y) (hz t y) _ (hx s t y)
  have FY (c : ShoulderAvg) (x : ℝ) : ShoulderLip (F c x) :=
    fun s t => c.contract _ _ (hz x s) (hz x t) _ (hy x s t)
  have FB (c : ShoulderAvg) (x : ℝ) : ShoulderBound (F c x) :=
    fun y => c.bounded _ (hz x y) (hb x y)
  have GX (b c : ShoulderAvg) : ShoulderLip (G b c) :=
    b.coordinate (F c) (FX c) (FY c)
  have GB (b c : ShoulderAvg) : ShoulderBound (G b c) :=
    fun x => b.bounded _ (FY c x) (FB c x)
  have D1 : |shoulderJointAverage A B C f-shoulderJointAverage A B C' f|≤e₃ := by
    apply A.contract _ _ (GX B C) (GX B C')
    intro x
    exact B.contract _ _ (FY C x) (FY C' x) e₃ (fun y => c _ (hz x y) (hb x y))
  have D2 : |shoulderJointAverage A B C' f-shoulderJointAverage A B' C' f|≤e₂ :=
    A.contract _ _ (GX B C') (GX B' C') e₂ (fun x => b _ (FY C' x) (FB C' x))
  have D3 : |shoulderJointAverage A B' C' f-shoulderJointAverage A' B' C' f|≤e₁ :=
    a _ (GX B' C') (GB B' C')
  have R := abs_sub_le (shoulderJointAverage A B C f) (shoulderJointAverage A B C' f)
    (shoulderJointAverage A' B' C' f)
  have R' := abs_sub_le (shoulderJointAverage A B C' f) (shoulderJointAverage A B' C' f)
    (shoulderJointAverage A' B' C' f)
  linarith only [D1,D2,D3,R,R']

theorem shoulder_integral_cap_test {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω→ℝ)
    (hx : Measurable X) (ix : Integrable X P) (px : ∀ᵐ x ∂P, 0≤X x)
    (f : ℝ→ℝ) (lip : ShoulderLip f) (bounded : ShoulderBound f) :
    |(∫ x,f (X x) ∂P)-f 0|≤2*(∫ x,min (X x) 1 ∂P) := by
  have I := shoulder_lipschitz_test_integrable P hx ix f lip
  have C : (∫ _ : Ω,f 0 ∂P)=f 0 := by simp [measureReal_def]
  rw [←C,←integral_sub I (integrable_const _)]
  have M : (fun x => min (X x) 1) = fun x => X x+1-max (X x) 1 := by
    funext x; linarith only [min_add_max (X x) (1:ℝ)]
  have J : Integrable (fun x => min (X x) 1) P := by
    rw [M]
    exact (ix.add (integrable_const 1)).sub (integrable_stage_max P ix 1)
  calc
    _ ≤ ∫ x,|f (X x)-f 0| ∂P := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (f:=fun x => f (X x)-f 0) (μ:=P)
    _ ≤ ∫ x,2*min (X x) 1 ∂P := by
      apply integral_mono_ae (I.sub (integrable_const _)).abs (J.const_mul 2)
      filter_upwards [px] with x p
      simp only [Pi.sub_apply]
      have H := lip (X x) 0
      rw [sub_zero,abs_of_nonneg p] at H
      rcases le_total (X x) 1 with q|q
      · rw [min_eq_left q]; linarith
      · rw [min_eq_right q]
        have B := abs_sub (f (X x)) (f 0)
        linarith only [B,bounded (X x),bounded 0]
    _ = _ := integral_const_mul 2 _

theorem shoulder_integral_sure_test {Γ : Type*} [MeasurableSpace Γ]
    (S : Measure Γ) [IsProbabilityMeasure S] (Z : Γ→ℝ)
    (hz : Measurable Z) (iz : Integrable Z S)
    (f : ℝ→ℝ) (lip : ShoulderLip f) :
    |(∫ z,f (Z z) ∂S)-f 1|≤∫ z,|Z z-1| ∂S := by
  have I := shoulder_lipschitz_test_integrable S hz iz f lip
  have C : (∫ _ : Γ,f 1 ∂S)=f 1 := by simp [measureReal_def]
  rw [←C,←integral_sub I (integrable_const _)]
  calc
    _ ≤ ∫ z,|f (Z z)-f 1| ∂S := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (f:=fun z => f (Z z)-f 1) (μ:=S)
    _ ≤ _ := integral_mono (I.sub (integrable_const _)).abs
      (iz.sub (integrable_const _)).abs (fun z => lip (Z z) 1)

/-- Full quantitative joint bounded-Lipschitz stability for independent
integrable normalized offers, conditional only on the same global root. -/
theorem integral_shoulder_joint_quantitative
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : Ω→ℝ) (Y : Ξ→ℝ) (Z : Γ→ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (ix : Integrable X P) (iy : Integrable Y Q) (iz : Integrable Z S)
    (px : ∀ᵐ x ∂P, 0≤X x) (py : ∀ᵐ y ∂Q, 0≤Y y) (pz : ∀ᵐ z ∂S, 0≤Z z)
    (hab : integralStage P X 0 ≤ integralStage Q Y 0)
    (hbc : integralStage Q Y 0 ≤ integralStage S Z 0)
    (hc : integralStage S Z 0=1)
    (root : FlexibleCoverBox unit)
    (near : -(12*(rF (integralStage P X) (integralStage Q Y) (integralStage S Z)-
        hF (integralStage P X) (integralStage Q Y) (integralStage S Z))-
        exactK*(3*hF (integralStage P X) (integralStage Q Y) (integralStage S Z))) <
      ((1:ℝ)/2^40)*(1/25)^2)
    (f : ℝ→ℝ→ℝ→ℝ)
    (fx : ∀ s t y z, |f s y z-f t y z|≤|s-t|)
    (fy : ∀ x s t z, |f x s z-f x t z|≤|s-t|)
    (fz : ∀ x y s t, |f x y s-f x y t|≤|s-t|)
    (fb : ∀ x y z, |f x y z|≤1) :
    let a:=integralStage P X 0
    let b:=integralStage Q Y 0
    let c:=1+a/2
    let q:=(b-a)/(c-a)
    let delta:=-(12*(rF (integralStage P X) (integralStage Q Y) (integralStage S Z)-
        hF (integralStage P X) (integralStage Q Y) (integralStage S Z))-
        exactK*(3*hF (integralStage P X) (integralStage Q Y) (integralStage S Z)))
    |(∫ x, (∫ y,(∫ z,f (X x) (Y y) (Z z) ∂S) ∂Q) ∂P)-
        ((1-q)*f 0 a 1+q*f 0 c 1)|≤(2121*(2:ℝ)^40+484)*delta := by
  dsimp only
  let a:=integralStage P X 0
  let b:=integralStage Q Y 0
  let c:=1+a/2
  let q:=(b-a)/(c-a)
  let delta:=-(12*(rF (integralStage P X) (integralStage Q Y) (integralStage S Z)-
        hF (integralStage P X) (integralStage Q Y) (integralStage S Z))-
        exactK*(3*hF (integralStage P X) (integralStage Q Y) (integralStage S Z)))
  have a0 : 0≤a := integral_nonneg (fun _ => le_max_right _ _)
  have ab : a≤b := hab
  have b1 : b≤1 := hc ▸ hbc
  have ac : a<c := by dsimp [c]; linarith
  have q0 : 0≤q := div_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr ac.le)
  have q1 : q≤1 := by
    apply (div_le_one (sub_pos.mpr ac)).2
    dsimp [c]; linarith only [b1,a0]
  have low := integral_shoulder_lowest_truncated P Q S X Y Z hx hy hz ix iy iz px py pz root hab hbc hc
  rw [←integral_truncation_identity P X ix px] at low
  have high := integral_shoulder_highest_stage P Q S X Y Z hx hy hz ix iy iz px py pz hab hbc hc root near
  rw [←integral_shoulder_abs_deviation S Z iz pz hc] at high
  have l (g : ℝ→ℝ) (gl : ShoulderLip g) (gb : ShoulderBound g) :
      |(shoulderIntegralAvg P X hx ix).avg g-(shoulderPointAvg 0).avg g|≤2*(2:ℝ)^40*delta := by
    have G := shoulder_integral_cap_test P X hx ix px g gl gb
    change (∫ x,min (X x) 1 ∂P)≤(2:ℝ)^40*delta at low
    change |(∫ x,g (X x) ∂P)-g 0|≤_
    linarith only [G,low]
  have m (g : ℝ→ℝ) (gl : ShoulderLip g) (_gb : ShoulderBound g) :
      |(shoulderIntegralAvg Q Y hy iy).avg g-(shoulderBinaryAvg q a c q0 q1).avg g|≤
      2*(789*(2:ℝ)^40+180)*delta :=
    integral_shoulder_middle_test P Q S X Y Z hx hy hz ix iy iz px py pz hab hbc hc root near g gl
  have h (g : ℝ→ℝ) (gl : ShoulderLip g) (_gb : ShoulderBound g) :
      |(shoulderIntegralAvg S Z hz iz).avg g-(shoulderPointAvg 1).avg g|≤
      (541*(2:ℝ)^40+124)*delta := by
    have G := shoulder_integral_sure_test S Z hz iz g gl
    change (∫ z,|Z z-1| ∂S)≤(541*(2:ℝ)^40+124)*delta at high
    change |(∫ z,g (Z z) ∂S)-g 1|≤_
    exact G.trans high
  have T := shoulder_joint_approx (shoulderIntegralAvg P X hx ix) (shoulderIntegralAvg Q Y hy iy)
    (shoulderIntegralAvg S Z hz iz) (shoulderPointAvg 0) (shoulderBinaryAvg q a c q0 q1)
    (shoulderPointAvg 1) f l m h fx fy fz fb
  change |(∫ x, (∫ y,(∫ z,f (X x) (Y y) (Z z) ∂S) ∂Q) ∂P)-
    ((1-q)*f 0 a 1+q*f 0 c 1)|≤_ at T
  change |(∫ x, (∫ y,(∫ z,f (X x) (Y y) (Z z) ∂S) ∂Q) ∂P)-
    ((1-q)*f 0 a 1+q*f 0 c 1)|≤(2121*(2:ℝ)^40+484)*delta
  linarith only [T]

#print axioms shoulder_joint_approx
#print axioms shoulder_integral_cap_test
#print axioms shoulder_integral_sure_test
#print axioms integral_shoulder_joint_quantitative
end
end SharpIntervals
