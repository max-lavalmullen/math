import MathProofs.WassersteinPoissonSurfaceIdentification
import MathProofs.WassersteinPoissonPlaqueTrace
import MathProofs.WassersteinShiftedKernel
import MathProofs.WassersteinShiftTimeLimit

/-! For the actual positive shift, its harmonic correction represents
the entropy of the flowed boundary law, not just an unspecified
Sobolev boundary datum. The remaining measure hypothesis is explicit. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter InnerProductSpace
open scoped ENNReal Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 2300000
variable {d q : ℕ} {K : Set (Coord q)}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "P" => ProbabilityMeasure K
local notation "T" => phaseCoordinatesToEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)
local notation "A₀" => (zeroDirichletGraph (Set.univ : Set E))

def ambientProbabilityLaw (g : P) : ProbabilityMeasure Y :=
  ⟨confinedLaw g,confinedLaw_isProbability g⟩

theorem actual_positive_shift_harmonic_boundary_rep {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (neqΩ : Ωᶜ.Nonempty)
    (ch : HasRigidLipschitzBoundaryCharts Ω)
    {R : ℝ} (r0 : 0 ≤ R) (sub : Ω ⊆ Metric.closedBall 0 R)
    (hK : IsCompact K) (neK : K.Nonempty)
    {κ : Kernel X Y} {a g : E → P} (mGbd : Measurable g)
    (la : ∀ x ∈ Ω, κ ((T).symm x) = confinedLaw (a x))
    (trace : MetricTraceOnBilipPlaques Ω κ (fun x ↦ ambientProbabilityLaw (g x)))
    {S : ℝ → P → P} {Ent : P → ℝ}
    (cs : ∀ z, Continuous (fun t ↦ S t z))
    (evi : IntegratedEVI (fun x y ↦ confinedProbabilityDist x y ^ 2) Ent S)
    (hE : LowerSemicontinuous Ent)
    (dec : ∀ x, AntitoneOn (fun t ↦ Ent (S t x)) (Ici 0))
    (ct : ∀ r ≥ (0:ℝ), ∀ x y, confinedProbabilityDist (S r x) (S r y) ≤ confinedProbabilityDist x y)
    (sg : ∀ r s, 0 ≤ r → 0 ≤ s → ∀ x, S (r+s) x = S r (S s x))
    {M : ℝ} (m0 : 0 ≤ M) (osc : ∀ x y, Ent x-Ent y ≤ M)
    {δ : ℝ} (δ0 : 0 < δ) (ξ : zeroDirichletGraph Ω) {φ : E → ℝ}
    (eφ : φ =ᵐ[ℒ] (⇑ξ.val.1)) (nφ : ∀ x, 0 ≤ φ x)
    {f : E → ℝ} {G : E → E} (mf : MemLp f 2 ℒ) (mg : MemLp G 2 ℒ)
    (ef : ∀ x ∈ Ω, f x = Ent (S (δ+φ x) (a x)))
    (weak : ∀ z, weakDirectionalDerivative ℒ Ω z f (directionGrad G z))
    {N : ℝ} (n0 : 0 ≤ N) (bf : ∀ᵐ x ∂(ℒ).restrict Ω, ‖f x‖ ≤ N)
    {u : A₀} {c : zeroDirichletGraph Ω}
    (uf : (⇑u.val.1) =ᵐ[(ℒ).restrict Ω] f) (ug : (⇑u.val.2) =ᵐ[(ℒ).restrict Ω] G)
    (cor : AmbientHarmonicCorrection u c)
    {h : E → ℝ} (hh : HarmonicOnNhd h Ω)
    (he : h =ᵐ[(ℒ).restrict Ω] (⇑(ambientCorrectedLift u c).val.1))
    {ω : Kernel Ω (frontier Ω)} [IsMarkovKernel ω] (rep : CanonicalWeakLiftKernel ω)
    (ac : ∀ x, ambientHarmonicFiber ω x ≪ sourceSurface Ω) :
    ∀ x : Ω, h x = ∫ y, Ent (S δ (g y)) ∂ambientHarmonicFiber ω x := by
  letI : OpensMeasurableSpace P := compact_probability_opensMeasurable hK neK
  have mB : Measurable (fun y ↦ Ent (S δ (g y))) := by
    have Q := variable_time_confined_law_measurable hK neK cs ct mGbd
      (show Measurable (fun _ : E ↦ δ) from measurable_const)
    simpa only [Function.comp_def,max_eq_left δ0.le] using hE.measurable.comp Q
  apply canonical_poisson_uses_actual_bilip_approach_trace oΩ bΩ neqΩ ch r0 sub mf mg weak n0 bf
    uf ug cor hh he rep ac mB
  intro p pr out
  have Tr : PhaseChartTransportTrace volume p.B p.T p.A p.g κ
      (fun x ↦ confinedLaw (g (p.A (x,p.g x)))) := trace p pr out
  have L := confined_poisson_shift_approach oΩ p out hK neK la Tr ξ eφ nφ cs evi hE
    dec ct sg m0 osc δ0.le
  filter_upwards [L,ae_restrict_mem p.mB] with x ⟨w,ew,_,lw⟩ hx
  refine ⟨fun t ↦ Ent (w t),?_,lw δ0⟩
  filter_upwards [ew,ae_restrict_mem measurableSet_Ioc] with t e ht
  rw [e,ef _ (p.inside x hx t ht)]

theorem actual_zero_regularization_preserves_metric_trace {Ω : Set E}
    (oΩ : IsOpen Ω) (hK : IsCompact K) (neK : K.Nonempty)
    {κ : Kernel X Y} {a g : E → P} (ma : Measurable a)
    (la : ∀ x ∈ Ω, κ ((T).symm x) = confinedLaw (a x))
    (trace : MetricTraceOnBilipPlaques Ω κ (fun x ↦ ambientProbabilityLaw (g x)))
    {S : ℝ → P → P} {Ent : P → ℝ}
    (cs : ∀ z, Continuous (fun t ↦ S t z)) (sz : ∀ z, S 0 z = z)
    (evi : IntegratedEVI (fun x y ↦ confinedProbabilityDist x y ^ 2) Ent S)
    (hE : LowerSemicontinuous Ent)
    (dec : ∀ x, AntitoneOn (fun t ↦ Ent (S t x)) (Ici 0))
    (ct : ∀ r ≥ (0:ℝ), ∀ x y, confinedProbabilityDist (S r x) (S r y) ≤ confinedProbabilityDist x y)
    (sg : ∀ r s, 0 ≤ r → 0 ≤ s → ∀ x, S (r+s) x = S r (S s x))
    {M : ℝ} (m0 : 0 ≤ M) (osc : ∀ x y, Ent x-Ent y ≤ M)
    (ξ : zeroDirichletGraph Ω) {φ : E → ℝ} (mφ : Measurable φ)
    (eφ : φ =ᵐ[ℒ] (⇑ξ.val.1)) (nφ : ∀ x, 0 ≤ φ x) :
    MetricTraceOnBilipPlaques Ω (variableShiftKernel hK neK cs ct ma mφ 0)
      (fun x ↦ ambientProbabilityLaw (g x)) := by
  let η : Kernel X Y := variableShiftKernel hK neK cs ct ma mφ 0
  let u (x : E) := S (φ x) (a x)
  have lu (x : E) (_ : x ∈ Ω) : η ((T).symm x) = confinedLaw (u x) := by
    change euclidSourceKernel (variableShiftKernel hK neK cs ct ma mφ 0) x = confinedLaw (u x)
    unfold variableShiftKernel
    rw [euclid_confinedMapKernel,zero_add,max_eq_left (nφ x)]
  intro p pr out
  have Tr : PhaseChartTransportTrace volume p.B p.T p.A p.g κ
      (fun x ↦ confinedLaw (g (p.A (x,p.g x)))) := trace p pr out
  have L := confined_poisson_shift_approach oΩ p out hK neK la Tr ξ eφ nφ cs evi hE
    dec ct sg m0 osc (δ:=0) le_rfl
  apply confined_approach_gives_transport_trace p hK neK lu
  filter_upwards [L] with x ⟨w,ew,lw,_⟩
  exact ⟨w,by simpa only [u,zero_add] using ew,by simpa only [sz] using lw⟩

#print axioms actual_positive_shift_harmonic_boundary_rep
#print axioms actual_zero_regularization_preserves_metric_trace
end
end WassersteinHarmonicMapUniqueness
