import MathProofs.OrderValueSharpGlobal.Core.ShoulderMiddleTransfer
namespace SharpIntervals
open OrderValue OrderValueDyadic MeasureTheory
noncomputable section

/-- Exact panel reduction transfers the quantitative distance-to-support
estimate to arbitrary integrable middle offers. -/
theorem integral_shoulder_middle_distance
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (Z : Γ → ℝ)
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
      ((1:ℝ)/2^40)*(1/25)^2) :
    let a:=integralStage P X 0
    let c:=1+a/2
    (∫ y,min |Y y-a| |Y y-c| ∂Q)≤(789*(2:ℝ)^40+180)*
      (-(12*(rF (integralStage P X) (integralStage Q Y) (integralStage S Z)-
        hF (integralStage P X) (integralStage Q Y) (integralStage S Z))-
        exactK*(3*hF (integralStage P X) (integralStage Q Y) (integralStage S Z)))) := by
  dsimp only
  let a:=integralStage P X 0
  let c:=1+a/2
  have ac : a<c := by dsimp [a,c]; linarith only [hab,hbc,hc]
  obtain ⟨n,m,k,A,B,C,am,bm,cm,ba,bc,bd,H,R⟩ :=
    integral_three_exact_finite_with_middle_panel_ae P Q S X Y Z hx hy hz ix iy iz px py pz a c
  rw [hF_stop,hiddenThree_value] at H
  rw [rF_stop,revealedThree_value] at R
  rw [←H,←R] at near ⊢
  have ab : mu A≤mu B := by rw [am,bm]; exact hab
  have bC : mu B≤mu C := by rw [bm,cm]; exact hbc
  have c1 : mu C=1 := cm.trans hc
  have D := shoulder_middle_distance A B C ab bC c1 root near
  rw [am] at D
  change (∑ i,B.p i*min |B.x i-a| |B.x i-c|)≤_ at D
  rw [finite_middle_distance_stage B ac,ba,bc,bd,bm] at D
  rw [integral_middle_distance_stage Q Y iy py ac]
  exact D

theorem shoulder_lipschitz_test_integrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} (hm : Measurable X)
    (hi : Integrable X P) (f : ℝ → ℝ) (lip : ∀ s t, |f s-f t|≤|s-t|) :
    Integrable (fun ω => f (X ω)) P := by
  have hf : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using lip x y
  have B : Integrable (fun ω => |X ω|+|f 0|) P := hi.abs.add (integrable_const _)
  apply B.mono' (hf.continuous.measurable.comp hm).aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  change |f (X ω)|≤|X ω|+|f 0|
  have H := abs_sub_le (f (X ω)) (f 0) 0
  rw [sub_zero,sub_zero] at H
  have L := lip (X ω) 0
  rw [sub_zero] at L
  linarith only [H,L]

/-- Integrating the elementary interpolation inequality is valid for
unbounded 1-Lipschitz tests as well. -/
theorem integral_shoulder_interpolation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω→ℝ) (hy : Measurable Y)
    (iy : Integrable Y P) {a c : ℝ} (h : a<c) (f : ℝ→ℝ) (lip : ∀ s t, |f s-f t|≤|s-t|) :
    let q:=((∫ y,Y y ∂P)-a)/(c-a)
    |(∫ y,f (Y y) ∂P)-((1-q)*f a+q*f c)|≤
      2*(∫ y,min |Y y-a| |Y y-c| ∂P) := by
  dsimp only
  let K:=(f c-f a)/(c-a)
  let L (s:ℝ):=f a+K*(s-a)
  have fI := shoulder_lipschitz_test_integrable P hy iy f lip
  have ya : Integrable (fun y => Y y-a) P := iy.sub (integrable_const a)
  have KL : Integrable (fun y => K*(Y y-a)) P := ya.const_mul K
  have LI : Integrable (fun y => L (Y y)) P := (integrable_const (f a)).add KL
  have D : Integrable (fun y => min |Y y-a| |Y y-c|) P := by
    have H : Integrable (fun y => |Y y-a|) P := (iy.sub (integrable_const a)).abs
    have C : Continuous (fun t : ℝ => min |t-a| |t-c|) := by fun_prop
    have M : Measurable (fun y => min |Y y-a| |Y y-c|) := C.measurable.comp hy
    apply H.mono' M.aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (abs_nonneg _) (abs_nonneg _))]
    exact min_le_left _ _
  have E : (∫ y,L (Y y) ∂P) =
    (1-((∫ y,Y y ∂P)-a)/(c-a))*f a+(((∫ y,Y y ∂P)-a)/(c-a))*f c := by
    dsimp [L]
    rw [integral_add (integrable_const (f a)) KL,integral_const_mul,
      integral_sub iy (integrable_const a),integral_const,integral_const]
    have hm : P.real Set.univ=1 := by simp [measureReal_def]
    rw [hm,one_smul,one_smul]
    dsimp [K]
    ring
  rw [←E,←integral_sub fI LI]
  calc
    _ ≤ ∫ y,|f (Y y)-L (Y y)| ∂P := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f:=fun y => f (Y y)-L (Y y))
    _ ≤ ∫ y,2*min |Y y-a| |Y y-c| ∂P := by
      apply integral_mono (fI.sub LI).abs (D.const_mul 2)
      intro y
      exact shoulder_interpolation_point h f lip
    _ = _ := integral_const_mul 2 _

#print axioms integral_shoulder_middle_distance
#print axioms shoulder_lipschitz_test_integrable
#print axioms integral_shoulder_interpolation
end
end SharpIntervals
