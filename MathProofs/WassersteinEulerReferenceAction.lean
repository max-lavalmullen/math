import MathProofs.WassersteinEulerUniformPrefix
import MathProofs.WassersteinTransportDualIncrement
import MathProofs.WassersteinPhaseEuclideanWeak
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The instantaneous Euclidean kinetic action is a smooth compact test
with uniform first and second spatial jets across the same time window. -/
open MeasureTheory MeasureTheory.Measure Set Filter Function
open scoped ENNReal ContDiff Topology Interval
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1900000
variable {q : ℕ}
local notation "Y" => Coord q
local notation "P" => (ℝ×Y)
local notation "H" => EuclideanSpace ℝ (Fin q)

theorem smooth_density_compact_observable_continuous {r F : P → ℝ} (rc : Continuous r)
    (r0 : ∀ x, 0 ≤ r x) (Fc : Continuous F) {S : Set Y} (cS : IsCompact S)
    (F0 : ∀ t, ∀ z ∉ S, F (t,z) = 0) {a b : ℝ} :
    let μ (t : ℝ) : Measure Y := volume.withDensity (fun z ↦ ENNReal.ofReal (r (t,z)))
    ContinuousOn (fun t ↦ ∫ z, F (t,z) ∂μ t) (Icc a b) := by
  intro μ
  let ν := (volume : Measure Y).restrict S
  let G (p : P) := r p*F p
  have cG : Continuous G := rc.mul Fc
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr cS.measure_lt_top.ne
  obtain ⟨C,BC⟩ := (isCompact_Icc.prod cS).exists_bound_of_continuousOn
    (f:=G) (s:=Icc a b ×ˢ S) cG.continuousOn
  have cr : ContinuousOn (fun t ↦ ∫ z, G (t,z) ∂ν) (Icc a b) := by
    apply continuousOn_of_dominated (bound := fun _ ↦ C)
    · exact fun t _ ↦ (cG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · intro t ht
      filter_upwards [ae_restrict_mem cS.measurableSet] with z hz
      exact BC (t,z) ⟨ht,hz⟩
    · exact integrable_const _
    · exact ae_of_all _ fun z ↦ (cG.comp (continuous_id.prodMk continuous_const)).continuousOn
  have eq (t : ℝ) : (∫ z, F (t,z) ∂μ t) = ∫ z, G (t,z) ∂ν := by
    have m : Measurable (fun z ↦ ENNReal.ofReal (r (t,z))) :=
      (rc.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    rw [show μ t = _ from rfl,integral_withDensity_eq_integral_toReal_smul m
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (r0 _),smul_eq_mul]
    change (∫ z, G (t,z) ∂volume) = ∫ z, G (t,z) ∂ν
    rw [show ν = volume.restrict S from rfl,← integral_indicator cS.measurableSet]
    apply integral_congr_ae
    refine ae_of_all _ fun z ↦ ?_
    change G (t,z) = S.indicator (fun z ↦ G (t,z)) z
    by_cases hz : z ∈ S
    · exact (indicator_of_mem hz (fun z : Y ↦ G (t,z))).symm
    · rw [indicator_of_notMem hz]
      simp [G,F0 t z hz]
  simp_rw [eq]
  exact cr

theorem euclidean_kinetic_observable_regularity {V : P → Y} (Vs : ContDiff ℝ 2 V)
    {S : Set Y} (cS : IsCompact S) (sup : tsupport V ⊆ univ ×ˢ S) {a b : ℝ} :
    let F (p : P) := ‖dualEuclidean q (V p)‖^2
    ContDiff ℝ 2 F ∧ (∀ t, ∀ z ∉ S, F (t,z) = 0) ∧
    ∃ M : ℝ, 0 ≤ M ∧ (∀ t, ContDiff ℝ 2 (fun z : Y ↦ F (t,z))) ∧
      (∀ t, HasCompactSupport (fun z : Y ↦ F (t,z))) ∧
      (∀ t ∈ Icc a b, ∀ z, ‖fderiv ℝ (fun z : Y ↦ F (t,z)) z‖ ≤ M) ∧
      ∀ t ∈ Icc a b, ∀ y z : Y,
        ‖fderiv ℝ (fun z : Y ↦ F (t,z)) z-fderiv ℝ (fun z : Y ↦ F (t,z)) y‖ ≤ M*‖z-y‖ := by
  intro F
  let L : Y →L[ℝ] H := (phaseCoordinatesToEuclidean q).toContinuousLinearMap
  have Fs : ContDiff ℝ 2 F :=
    (contDiff_norm_sq ℝ).comp (L.contDiff.comp Vs)
  have Fspt : tsupport F ⊆ univ ×ˢ S := by
    apply closure_minimal _ (isClosed_univ.prod cS.isClosed)
    intro p hp
    apply sup
    apply subset_closure
    intro hv
    exact hp (by change ‖L (V p)‖^2 = 0; simp [hv])
  have hz (t : ℝ) (z : Y) (hn : z ∉ S) : F (t,z) = 0 := by
    by_contra hd
    exact hn (Fspt (subset_closure hd)).2
  obtain ⟨C,C0,cs,cc,bd,lip,_⟩ := compact_drift_slice_jets (a:=a) (b:=b) cS Fs Fspt
  exact ⟨Fs,hz,C,C0,cs,cc,fun t ht z ↦ (bd t ht z).2,fun t ht y z ↦ lip t ht z y⟩

#print axioms smooth_density_compact_observable_continuous
#print axioms euclidean_kinetic_observable_regularity
end
end WassersteinHarmonicMapUniqueness
