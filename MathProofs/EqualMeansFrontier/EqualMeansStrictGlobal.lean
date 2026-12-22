import MathProofs.EqualMeansFrontier.EqualMeansStrictConditional
import MathProofs.OrderValueScale
import MathProofs.OrderValueEqualMeansThreePoint
namespace OrderValue
open MeasureTheory
noncomputable section

def EqualMeanClassifies : Prop :=
  ∀ a b c : ℝ, 0≤a → a≤b → b≤c → c≤1 →
      equalFrontierBox a b c ∨ ∃ j : Fin 4, 0≤equalFrontierPoly j equalFrontierUpper a b c

theorem equal_unit_strict_from_classification (cover : EqualMeanClassifies)
    {n m t : ℕ} (X : Law n) (Y : Law m) (Z : Law t)
    (mx : mu X=1) (my : mu Y=1) (mz : mu Z=1) :
    4*equalFrontierLambda*rF (stop X) (stop Y) (stop Z) <
      (4*equalFrontierLambda+1)*hF (stop X) (stop Y) (stop Z) := by
  have P {n m t : ℕ} (X : Law n) (Y : Law m) (Z : Law t)
      (mx : mu X=1) (my : mu Y=1) (mz : mu Z=1)
      (xy : stop X 1≤stop Y 1) (yz : stop Y 1≤stop Z 1) :
      4*equalFrontierLambda*R3 X Y Z < (4*equalFrontierLambda+1)*H3 X Y Z := by
    have H := equal_unit_sorted_strict_from_cover cover X Y Z mx my mz xy yz
    simpa only [hF_stop,hiddenThree_value,rF_stop,revealedThree_value] using H
  simp only [hF_stop,hiddenThree_value,rF_stop,revealedThree_value]
  have swap₁ := (hr3_swap X Y Z).1
  have swap₂ := (hr3_swap X Y Z).2
  rcases le_total (stop X 1) (stop Y 1) with xy | yx
  · rcases le_total (stop Y 1) (stop Z 1) with yz | zy
    · exact P X Y Z mx my mz xy yz
    · rcases le_total (stop X 1) (stop Z 1) with xz | zx
      · rw [swap₂.1,swap₂.2]; exact P X Z Y mx mz my xz zy
      · rw [swap₂.1,swap₂.2,(hr3_swap X Z Y).1.1,(hr3_swap X Z Y).1.2]
        exact P Z X Y mz mx my zx xy
  · rcases le_total (stop X 1) (stop Z 1) with xz | zx
    · rw [swap₁.1,swap₁.2]; exact P Y X Z my mx mz yx xz
    · rcases le_total (stop Y 1) (stop Z 1) with yz | zy
      · rw [swap₁.1,swap₁.2,(hr3_swap Y X Z).2.1,(hr3_swap Y X Z).2.2]
        exact P Y Z X my mz mx yz zx
      · rw [swap₁.1,swap₁.2,(hr3_swap Y X Z).2.1,(hr3_swap Y X Z).2.2,
          (hr3_swap Y Z X).1.1,(hr3_swap Y Z X).1.2]
        exact P Z Y X mz my mx zy yx

theorem equal_positive_mean_strict_from_classification (cover : EqualMeanClassifies)
    {n m t : ℕ} (X : Law n) (Y : Law m) (Z : Law t)
    (m0 : 0<mu X) (my : mu Y=mu X) (mz : mu Z=mu X) :
    4*equalFrontierLambda*rF (stop X) (stop Y) (stop Z) <
      (4*equalFrontierLambda+1)*hF (stop X) (stop Y) (stop Z) := by
  let s := (mu X)⁻¹
  have sp : 0<s := inv_pos.mpr m0
  have E : s*mu X=1 := inv_mul_cancel₀ m0.ne'
  have nx : mu (scaleLaw s sp.le X)=1 := by rwa [mu_scale]
  have ny : mu (scaleLaw s sp.le Y)=1 := by rwa [mu_scale,my]
  have nz : mu (scaleLaw s sp.le Z)=1 := by rwa [mu_scale,mz]
  have Q := equal_unit_strict_from_classification cover _ _ _ nx ny nz
  simp only [hF_stop,hiddenThree_value,rF_stop,revealedThree_value,h3_scale,r3_scale] at Q ⊢
  apply lt_of_mul_lt_mul_left _ sp.le
  convert Q using 1 <;> ring

theorem equal_integrable_positive_mean_strict_from_classification (cover : EqualMeanClassifies)
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : MeasureTheory.Measure Ω) (Q : MeasureTheory.Measure Ξ) (S : MeasureTheory.Measure Γ)
    [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q] [MeasureTheory.IsProbabilityMeasure S]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (Z : Γ → ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (ix : MeasureTheory.Integrable X P) (iy : MeasureTheory.Integrable Y Q) (iz : MeasureTheory.Integrable Z S)
    (px : ∀ᵐ x ∂P,0≤X x) (py : ∀ᵐ x ∂Q,0≤Y x) (pz : ∀ᵐ x ∂S,0≤Z x)
    (mp : 0 < integralStage P X 0) (ab : integralStage Q Y 0=integralStage P X 0)
    (ac : integralStage S Z 0=integralStage P X 0) :
    4*equalFrontierLambda*rF (integralStage P X) (integralStage Q Y) (integralStage S Z) <
      (4*equalFrontierLambda+1)*hF (integralStage P X) (integralStage Q Y) (integralStage S Z) := by
  obtain ⟨A,B,C,ma,mb,mc,h,r⟩ := integral_three_exact_three_point_equal_means_ae
    P Q S X Y Z hx hy hz ix iy iz px py pz ab ac
  rw [←h,←r]
  exact equal_positive_mean_strict_from_classification cover A B C (ma.symm ▸ mp)
    (mb.trans (ab.trans ma.symm)) (mc.trans (ac.trans ma.symm))

#print axioms equal_unit_strict_from_classification
#print axioms equal_positive_mean_strict_from_classification
#print axioms equal_integrable_positive_mean_strict_from_classification
end
end OrderValue
