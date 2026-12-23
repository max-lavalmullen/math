import MathProofs.WassersteinTransportDualIncrement
import MathProofs.WassersteinNonlocalScaling

/-! Integrating the metric dual inequality over the **same** truncated
pairs and normalization as the manuscript's nonlocal Dirichlet energy. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ} {K : Set (Coord q)}
local notation "X" => SourceEuclidean d
local notation "Y" => Coord q
local notation "H" => EuclideanSpace ℝ (Fin q)
local notation "eH" => dualEuclidean q

def metricDualDelta (a : X → ProbabilityMeasure K) (φ : X → X → H → ℝ)
    (t : ℝ) (x z : X) : ℝ :=
  ((∫ y : Y, φ x z (eH y) ∂confinedLaw (a (x+t • z))) -
    ∫ y : Y, φ x z (eH y) ∂confinedLaw (a x))/t

def metricDualNorm (a : X → ProbabilityMeasure K) (G : X → X → H → H)
    (x z : X) : ℝ := (∫ y : Y, ‖G x z (eH y)‖^2 ∂confinedLaw (a x))/2

def metricDualPair (Ω : Set X) (t : ℝ) (F : X → X → ℝ) (p : X×X) :=
  Ω.indicator (fun _ ↦ F p.1 p.2) (p.1+t • p.2)

def dualPairMeasure (Ω : Set X) : Measure (X×X) :=
  (volume.restrict Ω).prod (volume.restrict (sourceBall d))

def metricDualEnergy (Ω : Set X) (a : X → ProbabilityMeasure K)
    (φ : X → X → H → ℝ) (G : X → X → H → H) (t : ℝ) : ℝ :=
  (∫ p, metricDualPair Ω t (fun x z ↦ metricDualDelta a φ t x z-metricDualNorm a G x z) p
    ∂dualPairMeasure Ω)/lmtvCd d

theorem metric_dual_weighted_lower
    (hd : 0 < d) {Ω : Set X} (hΩ : MeasurableSet Ω) (hK : IsCompact K)
    (a : X → ProbabilityMeasure K) (φ : X → X → H → ℝ) (G : X → X → H → H)
    {t L : ℝ} (ht : 0 < t)
    (cφ : ∀ x z, Continuous (φ x z)) (cG : ∀ x z, Continuous (G x z))
    (Tay : ∀ x ∈ Ω, ∀ z ∈ sourceBall d, ∀ u ∈ eH '' K, ∀ v ∈ eH '' K,
      φ x z v-φ x z u-⟪G x z u,v-u⟫_ℝ ≤ L*‖v-u‖^2)
    (iD : Integrable (metricDualPair Ω t (fun x z ↦ metricDualDelta a φ t x z-metricDualNorm a G x z))
      (dualPairMeasure Ω))
    (iQ : Integrable (metricDualPair Ω t (fun x z ↦ confinedProbabilityDist (a x) (a (x+t • z))^2))
      (dualPairMeasure Ω)) :
    metricDualEnergy Ω a φ G t ≤
      (1+2*t*L)*lmtvDirApprox Ω t (fun x y ↦ confinedProbabilityDist (a x) (a y)^2) := by
  let D := metricDualPair Ω t (fun x z ↦ metricDualDelta a φ t x z-metricDualNorm a G x z)
  let Q := metricDualPair Ω t (fun x z ↦ confinedProbabilityDist (a x) (a (x+t • z))^2)
  let c := (1+2*t*L)/(2*t^2)
  have aeS : ∀ᵐ p ∂dualPairMeasure Ω, p.1 ∈ Ω ∧ p.2 ∈ sourceBall d := by
    exact (ae_prod_iff_ae_ae (p := fun p : X×X ↦ p.1 ∈ Ω ∧ p.2 ∈ sourceBall d)
      ((hΩ.preimage measurable_fst).inter
        (Metric.isClosed_closedBall.measurableSet.preimage measurable_snd))).2
      (by filter_upwards [ae_restrict_mem hΩ] with x hx
          filter_upwards [ae_restrict_mem (Metric.isClosed_closedBall.measurableSet :
            MeasurableSet (sourceBall d))] with z hz
          exact ⟨hx,hz⟩)
  have I : ∀ᵐ p ∂dualPairMeasure Ω, D p ≤ c*Q p := by
    filter_upwards [aeS] with p hp
    by_cases B : p.1+t • p.2 ∈ Ω
    · have HH := confined_transport_test_increment hK (a p.1) (a (p.1+t • p.2))
        (cφ _ _) (cG _ _) ht (Tay p.1 hp.1 p.2 hp.2)
      simpa only [D,Q,metricDualPair,indicator_of_mem B,metricDualDelta,metricDualNorm,c,mul_div_assoc,
        div_mul_eq_mul_div] using HH
    · simp [D,Q,metricDualPair,B]
  have Lb := integral_mono_ae iD (iQ.const_mul c) I
  change (∫ p, D p ∂dualPairMeasure Ω) ≤ ∫ p, c*Q p ∂dualPairMeasure Ω at Lb
  rw [integral_const_mul] at Lb
  have r := div_le_div_of_nonneg_right Lb (lmtvCd_pos hd).le
  rw [lmtv_metric_rescale hΩ _ ht, lmtvDirDirectional]
  have eq : (∫ p, Q p ∂dualPairMeasure Ω) =
      ∫ x in Ω, ∫ z in sourceBall d,
        Ω.indicator (fun _ ↦ confinedProbabilityDist (a x) (a (x+t • z))^2) (x+t • z) := by
    exact integral_prod Q iQ
  change (∫ p, D p ∂dualPairMeasure Ω)/lmtvCd d ≤ _
  rw [← eq]
  refine r.trans_eq ?_
  dsimp [c]
  field_simp
  <;> ring

#print axioms metric_dual_weighted_lower
end
end WassersteinHarmonicMapUniqueness
