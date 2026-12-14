import MathProofs.WassersteinNonlocalUpperFromSegments
import MathProofs.WassersteinBadChordCollar

/-! A sharp comparison between the isotropic nonlocal action and the
actual quadratic kinetic action, once the directional segment estimate
has been established. The segment estimate is explicit, not inferred
from endpoints lying in a potentially nonconvex domain. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ}
local notation "X" => SourceEuclidean d
local notation "Y" => Coord q
local notation "H" => EuclideanSpace ℝ (Fin q)
local notation "ℒ" => (volume : Measure X)
local notation "V" => Measure.restrict ℒ (sourceBall d)

theorem lmtv_dir_upper_from_average_with_remainder {Ω : Set X} (hΩ : MeasurableSet Ω) (hd : 0<d)
    (cost : X → X → ℝ) {t : ℝ} (ht : 0<t)
    (iQ : Integrable (metricDualPair Ω t (fun x z ↦ cost x (x+t • z))) (dualPairMeasure Ω))
    {g : X×X → ℝ} (mg : Measurable g) (ng : ∀ p, 0 ≤ g p)
    (ig : Integrable g ((ℒ).prod V))
    {r : X×X → ℝ} (ir : Integrable r (dualPairMeasure Ω))
    (seg : ∀ᵐ p : X×X ∂dualPairMeasure Ω,
      metricDualPair Ω t (fun x z ↦ cost x (x+t • z)) p ≤
        t^2 * ((∫ u, g (p.1+(u*t) • p.2,p.2) ∂directionTime)+r p)) :
    lmtvDirApprox Ω t cost ≤ (∫ p, g p ∂(ℒ).prod V) / (2*lmtvCd d) +
      (∫ p, r p ∂dualPairMeasure Ω) / (2*lmtvCd d) := by
  let Q := metricDualPair Ω t (fun x z ↦ cost x (x+t • z))
  let N (p : X×X) := ∫ u : ℝ, g (p.1+(u*t) • p.2,p.2) ∂directionTime
  letI : IsFiniteMeasure V := ⟨by rw [Measure.restrict_apply_univ]; exact (sourceBall_compact d).measure_lt_top⟩
  obtain ⟨iN,eq⟩ := integral_directional_average ℒ V mg ng ig t
  change Integrable N ((ℒ).prod V) at iN
  change (∫ p, N p ∂(ℒ).prod V) = _ at eq
  have sub : dualPairMeasure Ω ≤ (ℒ).prod V := by
    change ((ℒ).restrict Ω).prod V ≤ (ℒ).prod V
    rw [Measure.restrict_prod_eq_prod_univ]
    exact Measure.restrict_le_self
  have iND := iN.mono_measure sub
  have step₁ := integral_mono_ae iQ ((iND.add ir).const_mul (t^2)) seg
  have step₂ : (∫ p, N p ∂dualPairMeasure Ω) ≤ ∫ p, N p ∂(ℒ).prod V :=
    integral_mono_measure sub (ae_of_all _ fun p ↦ integral_nonneg (fun _ ↦ ng _)) iN
  rw [eq] at step₂
  change (∫ p, Q p ∂dualPairMeasure Ω) ≤ ∫ p, t^2 * (N p + r p) ∂dualPairMeasure Ω at step₁
  rw [integral_const_mul,integral_add iND ir] at step₁
  have B := step₁.trans (mul_le_mul_of_nonneg_left (add_le_add_right step₂ _) (sq_nonneg t))
  have p : 0 < 2*lmtvCd d*t^2 := by have c := lmtvCd_pos hd; positivity
  have C := div_le_div_of_nonneg_right B p.le
  rw [lmtv_metric_rescale hΩ _ ht]
  unfold lmtvDirDirectional
  have hI : (∫ p, Q p ∂dualPairMeasure Ω) =
      ∫ x in Ω, ∫ z in sourceBall d, Ω.indicator (fun _ ↦ cost x (x+t • z)) (x+t • z) :=
    integral_prod Q iQ
  rw [← hI]
  refine C.trans_eq ?_
  have c := (lmtvCd_pos hd).ne'
  field_simp [ht.ne',c] <;> ring


theorem interior_and_collar_pointwise_upper {Ω : Set X} {t : ℝ} (ht : 0 ≤ t)
    {Q A R : X×X → ℝ}
    (nn : ∀ p, 0 ≤ A p) (nr : ∀ p, 0 ≤ R p)
    (good : ∀ᵐ p ∂dualPairMeasure Ω, straightInterior Ω p.1 (t • p.2) →
      Q p ≤ t^2*A p)
    (bad : ∀ᵐ p ∂dualPairMeasure Ω, p.1 ∈ chordCollar Ω t →
      ¬straightInterior Ω p.1 (t • p.2) → Q p ≤ t^2*R p)
    (mΩ : MeasurableSet Ω) :
    ∀ᵐ p ∂dualPairMeasure Ω, Q p ≤ t^2*(A p + R p) := by
  let U := (ℒ).restrict Ω
  haveI : IsFiniteMeasure V := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (sourceBall_compact d).measure_lt_top⟩
  have h₁ : ∀ᵐ p ∂dualPairMeasure Ω, p.1 ∈ Ω :=
    (Measure.quasiMeasurePreserving_fst (μ:=U) (ν:=V)).ae (ae_restrict_mem mΩ)
  have h₂ : ∀ᵐ p ∂dualPairMeasure Ω, p.2 ∈ sourceBall d :=
    (Measure.quasiMeasurePreserving_snd (μ:=U) (ν:=V)).ae
      (ae_restrict_mem (sourceBall_compact d).measurableSet)
  filter_upwards [good,bad,h₁,h₂] with p hg hb h1 h2
  by_cases h : straightInterior Ω p.1 (t • p.2)
  · exact (hg h).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (nr p)) (sq_nonneg t))
  · have norm : ‖p.2‖ ≤ 1 := by simpa only [sourceBall,Metric.mem_closedBall,dist_zero_right] using h2
    exact (hb (bad_straight_chord_mem_collar ht norm h1 h) h).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (nn p)) (sq_nonneg t))

#print axioms lmtv_dir_upper_from_average_with_remainder
#print axioms interior_and_collar_pointwise_upper
end
end WassersteinHarmonicMapUniqueness
