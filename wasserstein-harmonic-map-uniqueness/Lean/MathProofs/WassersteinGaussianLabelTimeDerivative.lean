import MathProofs.WassersteinGaussianTimeDensity
import MathProofs.WassersteinGaussianActualLabel

/-! Differentiate the integrated label-square statistic under the
target integral at every strictly positive heat time. -/
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped NNReal ENNReal BigOperators Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

def realHeatLabelRatio {q : ℕ} (μ ν : Measure (HeatCoord q)) (t : ℝ) (z : HeatCoord q) : ℝ :=
  ((1/2:ℝ)*realHeatDensity μ t z)/realHeatDensity (equalMixture μ ν) t z

def realHeatLabelStatistic {q : ℕ} (μ ν : Measure (HeatCoord q)) (t : ℝ) : ℝ :=
  ∫ z, ((1/2:ℝ)*realHeatDensity μ t z)^2 / realHeatDensity (equalMixture μ ν) t z

theorem realHeatLabelRatio_eq_posterior {q : ℕ} (μ ν : Measure (HeatCoord q))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 < t) (z : HeatCoord q) :
    realHeatLabelRatio μ ν t z =
      observationPredictor (gaussianHeatObservation _ (Real.toNNReal_pos.mpr ht).ne') (equalMixture μ ν)
        (mixtureLabel μ ν) z := by
  unfold realHeatLabelRatio
  rw [realHeatDensity_eq_observation μ ht z,realHeatDensity_eq_observation (equalMixture μ ν) ht z]
  exact (gaussianActualLabel_posterior (Real.toNNReal_pos.mpr ht).ne' μ ν z).symm

theorem realHeatLabelRatio_bound {q : ℕ} (μ ν : Measure (HeatCoord q))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 < t) (z : HeatCoord q) :
    0 ≤ realHeatLabelRatio μ ν t z ∧ realHeatLabelRatio μ ν t z ≤ 1 := by
  rw [realHeatLabelRatio_eq_posterior μ ν ht z]
  exact gaussian_label_posterior_bounds _ _ (measurable_mixtureLabel _ _) (mixtureLabel_bounds μ ν) z

theorem realHeatLabelStatistic_hasDerivAt {q : ℕ} (μ ν : Measure (HeatCoord q))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {R : ℝ} (hR : 0 ≤ R) (hμ : ∀ᵐ y ∂μ, heatNormSq y ≤ R)
    (hM : ∀ᵐ y ∂equalMixture μ ν, heatNormSq y ≤ R)
    {t : ℝ} (ht : 0 < t) :
    let h := realHeatLabelRatio μ ν t
    HasDerivAt (realHeatLabelStatistic μ ν)
      (∫ z, h z*realHeatDensityTimeDeriv μ t z -
         (h z)^2*realHeatDensityTimeDeriv (equalMixture μ ν) t z) t := by
  intro h
  let M := equalMixture μ ν
  let a := t/2
  let b := 3*t/2
  let F (u : ℝ) (z : HeatCoord q) := ((1/2:ℝ)*realHeatDensity μ u z)^2/realHeatDensity M u z
  let D (u : ℝ) (z : HeatCoord q) := realHeatLabelRatio μ ν u z*realHeatDensityTimeDeriv μ u z-
    (realHeatLabelRatio μ ν u z)^2*realHeatDensityTimeDeriv M u z
  have der (u : ℝ) (hp : 0 < u) (z : HeatCoord q) : HasDerivAt (fun u ↦ F u z) (D u z) u := by
    have L := (realHeatDensity_hasDerivAt_time μ hR hμ hp z).const_mul (1/2:ℝ)
    have J := realHeatDensity_hasDerivAt_time M hR hM hp z
    have R : 0 < realHeatDensity M u z := by
      rw [realHeatDensity_eq_observation M hp z]
      exact gaussianMass_positive (Real.toNNReal_pos.mpr hp).ne' M z
    convert (L.pow 2).div J R.ne' using 1
    dsimp [D,realHeatLabelRatio,M]
    field_simp [R.ne']
    ring
  obtain ⟨P,iP,P0,PB⟩ := gaussianRealHeat_time_uniform_envelope (q:=q) (a:=a) (b:=b)
    (by dsimp [a]; positivity) (by dsimp [a,b]; linarith) hR
  have interval (u : ℝ) (hu : u∈ball t (t/2)) : a ≤ u ∧ u ≤ b := by
    rw [mem_ball,Real.dist_eq,abs_lt] at hu
    dsimp [a,b]
    constructor <;> linarith [hu.1,hu.2]
  have mF (u : ℝ) : Measurable (F u) :=
    ((realHeatDensity_measurable μ u).const_mul (1/2:ℝ) |>.pow_const 2).div (realHeatDensity_measurable M u)
  have mh (u : ℝ) : Measurable (realHeatLabelRatio μ ν u) :=
    ((realHeatDensity_measurable μ u).const_mul (1/2:ℝ)).div (realHeatDensity_measurable M u)
  have mD : Measurable (D t) :=
    ((mh t).mul (realHeatDensityTimeDeriv_measurable μ t)).sub
      (((mh t).pow_const 2).mul (realHeatDensityTimeDeriv_measurable M t))
  have iF : Integrable (F t) volume := by
    apply iP.mono' (mF t).aestronglyMeasurable
    exact Eventually.of_forall fun z ↦ by
      let l := realHeatLabelRatio μ ν t z
      have J := realHeatDensity_time_bounds μ hμ (t:=t) z
        (PB (show a ≤ t by dsimp [a]; linarith) (show t ≤ b by dsimp [b]; linarith) · z)
      have rr := realHeatLabelRatio_bound μ ν ht z
      have E : F t z = ((1/2:ℝ)*realHeatDensity μ t z)*l := by
        dsimp only [F,l,realHeatLabelRatio,M]
        rw [div_eq_mul_inv,div_eq_mul_inv]
        ring
      change |F t z| ≤ P z
      rw [E,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),abs_of_nonneg rr.1]
      exact (mul_le_of_le_one_right (by positivity) rr.2).trans
        ((mul_le_of_le_one_left (abs_nonneg _) (by norm_num : (1/2:ℝ) ≤ 1)).trans J.1)
  have bd : ∀ᵐ z ∂volume, ∀ u ∈ ball t (t/2), ‖D u z‖ ≤ 2*P z := by
    exact Eventually.of_forall fun z u hu ↦ by
      obtain ⟨hua,hub⟩ := interval u hu
      have hp : 0 < u := (half_pos ht).trans_le hua
      have bound := realHeatLabelRatio_bound μ ν hp z
      have Jμ := realHeatDensity_time_bounds μ hμ (t:=u) z (PB hua hub · z)
      have JM := realHeatDensity_time_bounds M hM (t:=u) z (PB hua hub · z)
      let k := realHeatLabelRatio μ ν u z
      change |k*realHeatDensityTimeDeriv μ u z - k^2*realHeatDensityTimeDeriv M u z| ≤ _
      apply (abs_sub _ _).trans
      simp only [abs_mul,abs_of_nonneg (show 0 ≤ k from bound.1),abs_of_nonneg (sq_nonneg k)]
      have hsq : k^2 ≤ 1 := by simpa using pow_le_pow_left₀ bound.1 bound.2 2
      have E := add_le_add
        ((mul_le_of_le_one_left (abs_nonneg _) bound.2).trans Jμ.2)
        ((mul_le_of_le_one_left (abs_nonneg _) hsq).trans JM.2)
      exact E.trans_eq (by ring)
  have all : ∀ᵐ z ∂volume, ∀ u ∈ ball t (t/2), HasDerivAt (fun u ↦ F u z) (D u z) u :=
    Eventually.of_forall fun z u hu ↦ der u ((half_pos ht).trans_le (interval u hu).1) z
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume) (F:=F) (F':=D)
    (x₀:=t) (ε:=t/2) (bound:=fun z ↦ 2*P z) (half_pos ht)
    (Eventually.of_forall fun u ↦ (mF u).aestronglyMeasurable) iF mD.aestronglyMeasurable bd
    (iP.const_mul 2) all).2

#print axioms realHeatLabelStatistic_hasDerivAt
end
end WassersteinHarmonicMapUniqueness
