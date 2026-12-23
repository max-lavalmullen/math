import MathProofs.WassersteinKineticLawLSC
import MathProofs.WassersteinShiftedKernel

/-! Lower semicontinuity for the actual varying-time flow as the
positive regularization time is removed. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ} {K : Set (Coord q)}
local notation "E" => SourceEuclidean d
local notation "X" => Coord d
local notation "Y" => Coord q
local notation "P" => ProbabilityMeasure K
local notation "π" => EuclideanSpace.measurableEquiv (Fin d)

def variableShiftKernel (hK : IsCompact K) (neK : K.Nonempty)
    {S : ℝ → P → P} (cs : ∀ z, Continuous (fun t ↦ S t z))
    (ct : ∀ t ≥ (0:ℝ), ∀ z w, confinedProbabilityDist (S t z) (S t w) ≤ confinedProbabilityDist z w)
    {a : E → P} (ma : Measurable a) {φ : E → ℝ} (mφ : Measurable φ) (δ : ℝ) : Kernel X Y :=
  confinedMapKernel (fun x ↦ S (max (δ+φ x) 0) (a x))
    (variable_time_confined_law_measurable hK neK cs ct ma (measurable_const.add mφ))

theorem variable_shift_kernel_markov (hK : IsCompact K) (neK : K.Nonempty)
    {S : ℝ → P → P} (cs : ∀ z, Continuous (fun t ↦ S t z))
    (ct : ∀ t ≥ (0:ℝ), ∀ z w, confinedProbabilityDist (S t z) (S t w) ≤ confinedProbabilityDist z w)
    {a : E → P} (ma : Measurable a) {φ : E → ℝ} (mφ : Measurable φ) (δ : ℝ) :
    IsMarkovKernel (variableShiftKernel hK neK cs ct ma mφ δ) := by
  unfold variableShiftKernel
  infer_instance

theorem actual_shift_removal_kinetic_liminf (hK : IsCompact K) (neK : K.Nonempty)
    {S : ℝ → P → P} (cs : ∀ z, Continuous (fun t ↦ S t z))
    (ct : ∀ t ≥ (0:ℝ), ∀ z w, confinedProbabilityDist (S t z) (S t w) ≤ confinedProbabilityDist z w)
    {a : E → P} (ma : Measurable a) {φ : E → ℝ} (mφ : Measurable φ)
    {Ω : Set X} [IsFiniteMeasure ((volume : Measure X).restrict Ω)] :
    dirichletEnergy Ω (variableShiftKernel hK neK cs ct ma mφ 0) ≤
      liminf (fun δ ↦ dirichletEnergy Ω (variableShiftKernel hK neK cs ct ma mφ δ)) (𝓝[>] 0) := by
  let κ := variableShiftKernel hK neK cs ct ma mφ
  let u (δ : ℝ) (x : X) := S (max (δ+φ ((π).symm x)) 0) (a ((π).symm x))
  have eq (δ : ℝ) (x : X) : κ δ x = confinedLaw (u δ x) := rfl
  have mk (δ : ℝ) : IsMarkovKernel (κ δ) := variable_shift_kernel_markov hK neK cs ct ma mφ δ
  letI := mk 0
  have conv (x : X) : Tendsto (fun δ ↦ u δ x) (𝓝[>] 0) (𝓝 (u 0 x)) := by
    have B : Continuous (fun δ : ℝ ↦ max (δ+φ ((π).symm x)) 0) :=
      (continuous_id.add continuous_const).max continuous_const
    exact ((cs (a ((π).symm x))).comp B).continuousAt.continuousWithinAt
  exact kinetic_liminf_of_fiber_weak_convergence κ (κ 0) mk u (u 0) eq (eq 0)
    (ae_of_all _ conv)

#print axioms variable_shift_kernel_markov
#print axioms actual_shift_removal_kinetic_liminf
end
end WassersteinHarmonicMapUniqueness
