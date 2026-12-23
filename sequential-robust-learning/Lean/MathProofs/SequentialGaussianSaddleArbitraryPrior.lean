import MathProofs.SequentialGaussianArbitraryPrior

open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem prior_twoPointPrior {b w : ℝ} (hb : 0 ≤ b) (hw : w ∈ Icc (0:ℝ) 1) :
    Prior (twoPointPrior b w) := by
  have hm : IsProbabilityMeasure (twoPointPrior b w) := ⟨by
    simp [twoPointPrior, ← ENNReal.ofReal_add (sub_nonneg.mpr hw.2) hw.1]⟩
  refine ⟨hm, ?_⟩
  simp [twoPointPrior, Measure.dirac_apply' _ measurableSet_Iio, not_lt.mpr hb]

theorem gaussianBayesValue_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 ≤ gaussianBayesValue μ :=
  integral_nonneg (fun a ↦ (gaussianRisk_bounded a _ (gaussianBayes_admissible μ).2).1)

theorem gaussianBayesValue_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    gaussianBayesValue μ ≤ 1 := by
  calc
    _ ≤ ∫ _a : ℝ, 1 ∂μ := integral_mono
      (integrable_gaussianRisk_of_admissible μ (gaussianBayes_admissible μ))
      (integrable_const _) (fun a ↦ (gaussianRisk_bounded a _ (gaussianBayes_admissible μ).2).2)
    _ = 1 := by simp

theorem ae_nonnegative_of_gaussianPrior (μ : Measure ℝ) (hμ : Prior μ) :
    ∀ᵐ a ∂μ, 0 ≤ a := by
  rw [ae_iff]
  simpa only [not_le] using hμ.2

theorem gaussian_joint_upper_of_contact_design {b w : ℝ} (hb : 0 < b)
    (hw : w ∈ Ioo (0:ℝ) 1)
    (hcontact : J b b w = J 0 b w)
    (hbound : ∀ a ≥ 0, J a b w ≤ J 0 b w) :
    gaussianValue = J 0 b w ∧ limitingMinimaxValue = J 0 b w := by
  let μ₀ := twoPointPrior b w
  let V := J 0 b w
  let D := gaussianBayes μ₀
  have hP : Prior μ₀ := prior_twoPointPrior hb.le ⟨hw.1.le,hw.2.le⟩
  letI : IsProbabilityMeasure μ₀ := hP.1
  have hD : ForecastAdmissible D := gaussianBayes_admissible μ₀
  have hJ (a : ℝ) : gaussianRisk a D = J a b w := by
    have he : D = saddleForecast b w := funext (fun s ↦ funext (fun z ↦
      gaussianBayes_twoPointPrior b w s z hw.1 hw.2))
    rw [he]; rfl
  have hV : gaussianBayesValue μ₀ = V := by
    change (∫ a, gaussianRisk a D ∂twoPointPrior b w) = J 0 b w
    rw [integral_twoPointPrior b w hw.1.le hw.2.le, hJ 0, hJ b, hcontact]
    ring
  have hlow : V ∈ gaussianBayesValue '' {μ | Prior μ} := ⟨μ₀,hP,hV⟩
  have hupper' : V ∈ upperBounds (gaussianBayesValue '' {μ | Prior μ}) := by
    rintro _ ⟨μ,hμ,rfl⟩
    letI : IsProbabilityMeasure μ := hμ.1
    calc
      _ ≤ ∫ a, gaussianRisk a D ∂μ := gaussianBayesValue_le_risk μ hD
      _ ≤ ∫ _a : ℝ, V ∂μ := integral_mono_ae
        (integrable_gaussianRisk_of_admissible μ hD) (integrable_const _)
        (ae_nonnegative_of_gaussianPrior μ hμ |>.mono (fun a ha ↦ (hJ a).trans_le (hbound a ha)))
      _ = V := by simp
  have hG : gaussianValue = V := le_antisymm
    (csSup_le ⟨V,hlow⟩ hupper') (le_csSup ⟨V,hupper'⟩ hlow)
  refine ⟨hG, ?_⟩
  let S := fun d : Forecast ↦ sSup ((fun a ↦ gaussianRisk a d) '' Ici 0)
  let C := {d | ForecastAdmissible d}
  change sInf (S '' C) = V
  have hS (d : Forecast) (hd : ForecastAdmissible d) :
      BddAbove ((fun a ↦ gaussianRisk a d) '' Ici 0) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨a,_,rfl⟩
    exact (gaussianRisk_bounded a d hd.2).2
  have hle : ∀ y ∈ S '' C, V ≤ y := by
    rintro _ ⟨d,hd,rfl⟩
    have hd' : ForecastAdmissible d := hd
    calc
      V = gaussianBayesValue μ₀ := hV.symm
      _ ≤ ∫ a, gaussianRisk a d ∂μ₀ := gaussianBayesValue_le_risk μ₀ hd'
      _ ≤ ∫ _a : ℝ, S d ∂μ₀ := integral_mono_ae
        (integrable_gaussianRisk_of_admissible μ₀ hd') (integrable_const _)
        (ae_nonnegative_of_gaussianPrior μ₀ hP |>.mono
          (fun a ha ↦ le_csSup (hS d hd') ⟨a,ha,rfl⟩))
      _ = S d := by simp
  have hSD : S D ∈ S '' C := ⟨D,hD,rfl⟩
  have hDb : S D ≤ V := by
    change sSup ((fun a ↦ gaussianRisk a D) '' Ici 0) ≤ V
    apply csSup_le
    · exact ⟨gaussianRisk 0 D,0,by simp,rfl⟩
    rintro _ ⟨a,ha,rfl⟩
    exact (hJ a).trans_le (hbound a ha)
  exact le_antisymm ((csInf_le ⟨V,hle⟩ hSD).trans hDb) (le_csInf ⟨S D,hSD⟩ hle)

theorem optimalGaussianPrior_twoPoint_repr_of_contacts {b w : ℝ}
    (hb : 0 < b) (hw : w ∈ Ioo (0:ℝ) 1)
    (hcontact : J b b w = J 0 b w)
    (hbound : ∀ a ≥ 0, J a b w ≤ J 0 b w)
    (hstrict : ∀ a ≥ 0, a ≠ 0 → a ≠ b → J a b w < J 0 b w)
    (μ : Measure ℝ) (hμ : isGaussianOptimalPrior μ) :
    ∃ v ∈ Icc (0:ℝ) 1, μ = twoPointPrior b v := by
  letI : IsProbabilityMeasure μ := hμ.1.1
  let D := gaussianBayes (twoPointPrior b w)
  let V := J 0 b w
  letI : IsProbabilityMeasure (twoPointPrior b w) :=
    (prior_twoPointPrior hb.le ⟨hw.1.le,hw.2.le⟩).1
  have hD : ForecastAdmissible D := gaussianBayes_admissible _
  have hJ (a : ℝ) : gaussianRisk a D = J a b w := by
    have he : D = saddleForecast b w := funext (fun s ↦ funext (fun z ↦
      gaussianBayes_twoPointPrior b w s z hw.1 hw.2))
    rw [he]; rfl
  have hj := integrable_gaussianRisk_of_admissible μ hD
  have hae := ae_nonnegative_of_gaussianPrior μ hμ.1
  have hle : ∀ᵐ a ∂μ, gaussianRisk a D ≤ V :=
    hae.mono (fun a ha ↦ (hJ a).trans_le (hbound a ha))
  have hmean : (∫ a, gaussianRisk a D ∂μ) = V := le_antisymm
    (by simpa using integral_mono_ae hj (integrable_const V) hle)
    (by change J 0 b w ≤ _
        rw [← (gaussian_joint_upper_of_contact_design hb hw hcontact hbound).1, ← hμ.2]
        exact gaussianBayesValue_le_risk μ hD)
  have hi : Integrable (fun a ↦ V - gaussianRisk a D) μ := (integrable_const V).sub hj
  have hzero : (∫ a, (V - gaussianRisk a D) ∂μ) = 0 := by
    rw [integral_sub (integrable_const V) hj, hmean]
    simp
  have heq := (integral_eq_zero_iff_of_nonneg_ae (hle.mono (fun _ ha ↦ sub_nonneg.mpr ha)) hi).mp hzero
  apply prior_eq_twoPointPrior_of_ae μ b hb.ne'
  filter_upwards [hae,heq] with a ha hz
  by_contra! hn
  have hh := hstrict a ha hn.1 hn.2
  rw [hJ] at hz
  change J 0 b w - J a b w = 0 at hz
  linarith

#print axioms gaussian_joint_upper_of_contact_design
#print axioms optimalGaussianPrior_twoPoint_repr_of_contacts

theorem gaussianBayes_twoPoint_weight_injective {b v w s z : ℝ}
    (hb : 0 < b) (hv : v ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1)
    (hs : 0 < s) (hz : 0 < z)
    (he : gaussianBayes (twoPointPrior b v) s z = gaussianBayes (twoPointPrior b w) s z) :
    v = w := by
  let m₀ := gaussianMarginal 0 s z
  let m₁ := gaussianMarginal b s z
  let y := gaussianOracle b s z
  have P₀ : 0 < m₀ := gaussianMarginal_pos 0 s z
  have P₁ : 0 < m₁ := gaussianMarginal_pos b s z
  have Pᵧ : 0 < y := by
    change 0 < Real.tanh (b * Real.sqrt s * z) / 2
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (div_pos (Real.sinh_pos_iff.mpr (mul_pos
      (mul_pos hb (Real.sqrt_pos.mpr hs)) hz)) (Real.cosh_pos _)) (by norm_num)
  have hD (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : 0 < (1-u)*m₀+u*m₁ := by
    by_cases H : u = 0
    · simpa [H] using P₀
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu.2) P₀.le)
        (mul_pos (lt_of_le_of_ne hu.1 (Ne.symm H)) P₁)
  have hE (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      gaussianBayes (twoPointPrior b u) s z = (u*(m₁*y))/((1-u)*m₀+u*m₁) := by
    unfold gaussianBayes
    rw [integral_twoPointPrior b u hu.1 hu.2, integral_twoPointPrior b u hu.1 hu.2,
      gaussianOracle_zero, mul_zero, mul_zero, zero_add]
  rw [hE v hv, hE w hw] at he
  have hh := (div_eq_div_iff (hD v hv).ne' (hD w hw).ne').mp he
  have hh' : (v-w)*(m₀*m₁*y) = 0 := by
    calc
      _ = (v*(m₁*y))*((1-w)*m₀+w*m₁) - (w*(m₁*y))*((1-v)*m₀+v*m₁) := by ring
      _ = 0 := sub_eq_zero.mpr hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh').resolve_right (mul_pos (mul_pos P₀ P₁) Pᵧ).ne')

theorem exists_positive_of_ae_gaussian_dates (P : ℝ × ℝ → Prop)
    (ha : ∀ᵐ p ∂(volume.restrict (Ioc (0:ℝ) 1)).prod (volume : Measure ℝ), P p) :
    ∃ s z : ℝ, 0 < s ∧ 0 < z ∧ P (s,z) := by
  let τ := volume.restrict (Ioc (0:ℝ) 1)
  have hpos : 0 < (τ.prod (volume : Measure ℝ))
      ((Ioc (0:ℝ) 1) ×ˢ (Ioc (0:ℝ) 1)) := by
    rw [Measure.prod_prod]
    simp [τ, Measure.restrict_apply, measurableSet_Ioc]
  by_contra! hn
  have hnull : (τ.prod (volume : Measure ℝ)) {p | ¬ P p} = 0 := ae_iff.mp ha
  have hsub : (Ioc (0:ℝ) 1) ×ˢ (Ioc (0:ℝ) 1) ⊆ {p | ¬ P p} :=
    fun p hp ↦ hn p.1 p.2 hp.1.1 hp.2.1
  exact hpos.ne' (measure_mono_null hsub hnull)

theorem gaussianOptimalPrior_unique_of_contact_design {b w : ℝ}
    (hb : 0 < b) (hw : w ∈ Ioo (0:ℝ) 1)
    (hcontact : J b b w = J 0 b w)
    (hbound : ∀ a ≥ 0, J a b w ≤ J 0 b w)
    (hstrict : ∀ a ≥ 0, a ≠ 0 → a ≠ b → J a b w < J 0 b w)
    (μ : Measure ℝ) : isGaussianOptimalPrior μ ↔ μ = twoPointPrior b w := by
  let μ₀ := twoPointPrior b w
  let D := gaussianBayes μ₀
  let V := J 0 b w
  have hP : Prior μ₀ := prior_twoPointPrior hb.le ⟨hw.1.le,hw.2.le⟩
  letI : IsProbabilityMeasure μ₀ := hP.1
  have hD : ForecastAdmissible D := gaussianBayes_admissible _
  have hJ (a : ℝ) : gaussianRisk a D = J a b w := by
    have he : D = saddleForecast b w := funext (fun s ↦ funext (fun z ↦
      gaussianBayes_twoPointPrior b w s z hw.1 hw.2))
    rw [he]; rfl
  have hG := (gaussian_joint_upper_of_contact_design hb hw hcontact hbound).1
  constructor
  · intro hμ
    letI : IsProbabilityMeasure μ := hμ.1.1
    have hmean : (∫ a, gaussianRisk a D ∂μ) = gaussianBayesValue μ := le_antisymm
      (calc
        _ ≤ ∫ _a : ℝ, V ∂μ := integral_mono_ae
          (integrable_gaussianRisk_of_admissible μ hD) (integrable_const V)
          (ae_nonnegative_of_gaussianPrior μ hμ.1 |>.mono
            (fun a ha ↦ (hJ a).trans_le (hbound a ha)))
        _ = gaussianBayesValue μ := by simp [V, hμ.2, hG])
      (gaussianBayesValue_le_risk μ hD)
    obtain ⟨s,z,hs,hz,hEq⟩ := exists_positive_of_ae_gaussian_dates _
      (gaussianBayes_eq_ae_of_integral_eq μ hD hmean)
    obtain ⟨v,hv,hr⟩ := optimalGaussianPrior_twoPoint_repr_of_contacts hb hw
      hcontact hbound hstrict μ hμ
    rw [hr] at hEq
    have hvw := gaussianBayes_twoPoint_weight_injective hb hv ⟨hw.1.le,hw.2.le⟩ hs hz hEq
    simpa [hvw] using hr
  · rintro rfl
    refine ⟨hP, ?_⟩
    rw [hG]
    change (∫ a, gaussianRisk a D ∂twoPointPrior b w) = J 0 b w
    rw [integral_twoPointPrior b w hw.1.le hw.2.le, hJ 0, hJ b, hcontact]
    ring

#print axioms gaussianOptimalPrior_unique_of_contact_design
end
end MathProofs.SequentialRobustLearning
