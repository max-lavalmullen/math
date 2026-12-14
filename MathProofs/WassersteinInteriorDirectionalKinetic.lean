import MathProofs.WassersteinChartPairKinetic
import MathProofs.WassersteinContinuousObliqueCoordinates

/-! Rescale the unit-speed plaque bound exactly. On genuine interior
chords the coefficient after averaging in time is t², with no geometry loss. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1800000
variable {d q : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "P" => Phase (d+1) q
local notation "T" => phaseCoordinatesToEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)

theorem normalized_chord_average {Ω : Set E} (κ : Kernel X Y) (v : Fin (d+1) → P → Y)
    (x z : E) (t : ℝ) (hz : z ≠ 0) :
    (t*‖z‖)^2*chordAverage Ω κ v (t*‖z‖) x (‖z‖⁻¹ • z)
      = t^2*chordAverage Ω κ v t x z := by
  have n : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  unfold chordAverage
  have I (u : ℝ) : (u*(t*‖z‖)) • (‖z‖⁻¹ • z) = (u*t) • z := by
    rw [smul_smul,← mul_assoc u t ‖z‖,mul_assoc (u*t),mul_inv_cancel₀ n,mul_one]
  simp_rw [I,chordAction_smul]
  have eq (u : ℝ) :
      Ω.indicator (fun w ↦ (‖z‖⁻¹)^2*chordAction κ v w z) (x+(u*t) • z) =
        (‖z‖⁻¹)^2*Ω.indicator (fun w ↦ chordAction κ v w z) (x+(u*t) • z) := by
    by_cases hx : x+(u*t) • z ∈ Ω <;> simp [hx]
  simp_rw [eq,integral_const_mul]
  field_simp
  <;> ring

theorem actual_fixed_direction_interior_chord {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {κ : Kernel X Y} [IsMarkovKernel κ] {v : Fin (d+1) → P → Y}
    (hv : AdmissibleVelocity ((T) ⁻¹' Ω) κ v) (mv : ∀ i, Measurable (v i))
    {K : Set Y} (hK : IsCompact K) (neK : K.Nonempty)
    (a : E → ProbabilityMeasure K)
    (matchLaw : ∀ x ∈ Ω, κ ((T).symm x) = confinedLaw (a x))
    (z : E) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂ℒ, straightInterior Ω x (t • z) →
      confinedProbabilityDist (a x) (a (x+t • z))^2 ≤ t^2*chordAverage Ω κ v t x z := by
  by_cases hz : z = 0
  · subst z
    refine ae_of_all _ fun x _ ↦ ?_
    letI : MetricSpace (ProbabilityMeasure K) := confinedWassersteinMetric hK neK
    simp only [smul_zero,add_zero]
    change dist (a x) (a x)^2 ≤ _
    rw [dist_self,zero_pow (by norm_num)]
    exact mul_nonneg (sq_nonneg _) (chordAverage_nonneg Ω κ v t x 0)
  let e : E := ‖z‖⁻¹ • z
  let h : ℝ := t*‖z‖
  have zn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have he : ‖e‖ = 1 := by
    rw [show e = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
      inv_mul_cancel₀ zn]
  have h0 : 0 < h := mul_pos ht (norm_pos_iff.mpr hz)
  have eq : h • e = t • z := by
    dsimp [h,e]
    rw [smul_smul,mul_assoc,mul_inv_cancel₀ zn,mul_one]
  obtain ⟨A,cA,mA,line⟩ := continuous_unit_direction_line_coordinates e he
  have J := euclidean_chord_from_chart oΩ bΩ ch hv mv hK neK a matchLaw mA cA line h0
  filter_upwards [J] with x hx inn
  rw [eq] at hx
  exact (hx inn).trans_eq (normalized_chord_average κ v x z t hz)

theorem actual_ae_direction_interior_chord {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {κ : Kernel X Y} [IsMarkovKernel κ] {v : Fin (d+1) → P → Y}
    (hv : AdmissibleVelocity ((T) ⁻¹' Ω) κ v) (mv : ∀ i, Measurable (v i))
    {K : Set Y} (hK : IsCompact K) (neK : K.Nonempty)
    (a : E → ProbabilityMeasure K)
    (matchLaw : ∀ x ∈ Ω, κ ((T).symm x) = confinedLaw (a x))
    (ρ σ : Measure E) [SFinite ρ] [SFinite σ] (hρ : ρ ≤ ℒ)
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ p ∂ρ.prod σ, straightInterior Ω p.1 (t • p.2) →
      confinedProbabilityDist (a p.1) (a (p.1+t • p.2))^2 ≤
        t^2*chordAverage Ω κ v t p.1 p.2 := by
  let F := κ.comap (T).symm (T).symm.continuous.measurable
  let Pr (x z : E) : Prop := straightInterior Ω x (t • z) →
    wassersteinSquared (F x) (F (x+t • z)) ≤ ENNReal.ofReal (t^2*chordAverage Ω κ v t x z)
  have mPr : MeasurableSet {p : E×E | Pr p.1 p.2} :=
    measurable_straight_kernel_inequality oΩ hK neK F a matchLaw
      (w:=fun p : E×E ↦ t • p.2) (continuous_snd.const_smul _)
      ((chordAverage_measurable oΩ.measurableSet κ mv t).const_mul _).ennreal_ofReal
  have eq (x z : E) (hp : straightInterior Ω x (t • z)) :
      wassersteinSquared (F x) (F (x+t • z)) =
        ENNReal.ofReal (confinedProbabilityDist (a x) (a (x+t • z))^2) := by
    have m : ∀ x ∈ Ω, F x = confinedLaw (a x) := matchLaw
    rw [m _ (straightInterior_start hp),m _ (straightInterior_end hp),
      confined_wassersteinSquared_eq_ofReal hK]
  have J : ∀ᵐ p ∂ρ.prod σ, Pr p.1 p.2 := by
    apply (ae_prod_iff_ae_ae mPr).mpr
    apply (ae_ae_comm mPr).mpr
    refine ae_of_all _ fun z ↦ ?_
    have go := (ae_mono hρ) (actual_fixed_direction_interior_chord oΩ bΩ ch hv mv hK neK a matchLaw z ht)
    filter_upwards [go] with x hx inn
    rw [eq _ _ inn]
    exact ENNReal.ofReal_le_ofReal (hx inn)
  filter_upwards [J] with p hp inside
  have r := hp inside
  rw [eq _ _ inside] at r
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _)
    (chordAverage_nonneg Ω κ v t p.1 p.2))).mp r

#print axioms normalized_chord_average
#print axioms actual_fixed_direction_interior_chord
#print axioms actual_ae_direction_interior_chord
end
end WassersteinHarmonicMapUniqueness
