import MathProofs.WassersteinShiftPoissonBoundaryTrace
import MathProofs.WassersteinPoissonTimeLimits
import MathProofs.WassersteinPoissonCrossLimits

/-! Two right limits of the actual entropy Poisson cross term. The
boundary law need only be Borel; continuity at zero is one-sided in
flow time, not continuity of entropy on the law space. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ} {K : Set (Coord q)}
local notation "E" => SourceEuclidean (d+1)
local notation "P" => ProbabilityMeasure K
local notation "ℒ" => (volume : Measure E)

def shiftedPoissonCross {Ω : Set E} (harmK : Kernel Ω (frontier Ω))
    (ψ : E → ℝ) (S : ℝ → P → P) (Ent : P → ℝ)
    (a g : E → P) (φ : E → ℝ) (ell δ : ℝ) : ℝ :=
  ∫ x : Ω, ψ x * (Ent (S (max (δ+ell*φ x) 0) (a x)) -
    ∫ y, Ent (S (max δ 0) (g y)) ∂ambientHarmonicKernel harmK x) ∂(ℒ).comap Subtype.val

theorem actual_poisson_cross_two_right_limits {Ω : Set E}
    (mΩ : MeasurableSet Ω) {harmK : Kernel Ω (frontier Ω)} [IsMarkovKernel harmK]
    (hK : IsCompact K) (neK : K.Nonempty)
    {S : ℝ → P → P} {Ent : P → ℝ}
    (cs : ∀ z, Continuous (fun t ↦ S t z))
    (ct : ∀ r ≥ (0:ℝ), ∀ x y, confinedProbabilityDist (S r x) (S r y) ≤ confinedProbabilityDist x y)
    (hE : LowerSemicontinuous Ent)
    (dec : ∀ x, AntitoneOn (fun t ↦ Ent (S t x)) (Ici 0))
    {a g : E → P} (ma : Measurable a) (mg : Measurable g)
    {φ : E → ℝ} (mφ : Measurable φ) (nφ : ∀ x, 0 ≤ φ x)
    {ψ : E → ℝ} (iψ : IntegrableOn ψ Ω ℒ)
    {M : ℝ} (bd : ∀ z, ‖Ent z‖ ≤ M) :
    (∀ ell ≥ 0, Tendsto (shiftedPoissonCross harmK ψ S Ent a g φ ell)
      (𝓝[>] (0:ℝ)) (𝓝 (shiftedPoissonCross harmK ψ S Ent a g φ ell 0))) ∧
    Tendsto (fun ell ↦ shiftedPoissonCross harmK ψ S Ent a g φ ell 0)
      (𝓝[>] (0:ℝ)) (𝓝 (shiftedPoissonCross harmK ψ S Ent a g φ 0 0)) := by
  letI : MetricSpace P := confinedWassersteinMetric hK neK
  letI : OpensMeasurableSpace P := compact_probability_opensMeasurable hK neK
  have ms (ell δ : ℝ) :
      Measurable (fun x : Ω ↦ Ent (S (max (δ+ell*φ x) 0) (a x))) :=
    (hE.measurable.comp (variable_time_confined_law_measurable hK neK cs ct ma
      (measurable_const.add (measurable_const.mul mφ)))).comp measurable_subtype_coe
  have mb (δ : ℝ) : Measurable (fun y ↦ Ent (S (max δ 0) (g y))) :=
    hE.measurable.comp (variable_time_confined_law_measurable hK neK cs ct mg measurable_const)
  have ip := (integrableOn_iff_comap_subtypeVal mΩ).mp iψ
  have right : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have point (z : P) {r c : ℝ} (r0 : 0 ≤ r) (c0 : 0 ≤ c) :
      Tendsto (fun t ↦ Ent (S (max (r+c*t) 0) z)) (𝓝[>] (0:ℝ)) (𝓝 (Ent (S r z))) := by
    refine (entropy_two_parameter_pointwise_right_limit cs hE dec z r0 c0).congr' ?_
    filter_upwards [right] with t ht
    rw [max_eq_left (add_nonneg r0 (mul_nonneg c0 ht.le))]
  constructor
  · intro ell l0
    unfold shiftedPoissonCross
    apply bounded_poisson_cross_tendsto (ambientHarmonicKernel harmK) _ ip (ms ell) mb
      (fun _ _ ↦ bd _) (fun _ _ ↦ bd _)
    · apply ae_of_all
      intro x
      have pos := mul_nonneg l0 (nφ x)
      simpa only [one_mul,zero_add,add_zero,max_eq_left pos,add_comm] using point (a x) pos zero_le_one
    · intro x
      apply ae_of_all
      intro y
      simpa only [zero_add,one_mul,max_self] using point (g y) (r:=0) le_rfl zero_le_one
  · unfold shiftedPoissonCross
    apply bounded_poisson_cross_tendsto (ambientHarmonicKernel harmK) _ ip
      (fun ell ↦ ms ell 0) (fun _ ↦ mb 0) (fun _ _ ↦ bd _) (fun _ _ ↦ bd _)
    · apply ae_of_all
      intro x
      simpa only [zero_mul,mul_zero,zero_add,add_zero,max_self,mul_comm] using point (a x) (r:=0) le_rfl (nφ x)
    · intro x
      exact ae_of_all _ (fun y ↦ tendsto_const_nhds)

#print axioms actual_poisson_cross_two_right_limits
end
end WassersteinHarmonicMapUniqueness
