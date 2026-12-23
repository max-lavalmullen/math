import MathProofs.WassersteinShiftedKernel
import MathProofs.WassersteinKineticExtendedComparison
import MathProofs.WassersteinEVIEntropyLimsup

/-! Recover a finite kinetic action and an actual weak entropy gradient
for the variable-time positive EVI shift. No finite-action assumption
on the shifted law, or assumed convergence of its nonlocal action. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 2400000
variable {d q : ℕ} {K : Set (Coord q)}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "P" => ProbabilityMeasure K
local notation "ℒ" => (volume : Measure E)

theorem actual_positive_time_shift_weak_comparison {Ω : Set X} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded (euclidSourceDomain Ω))
    (ch : HasRigidLipschitzBoundaryCharts (euclidSourceDomain Ω))
    {κ : Kernel X Y} [IsMarkovKernel κ] (finE : dirichletEnergy Ω κ < ⊤)
    (hK : IsCompact K) (neK : K.Nonempty) (a : E → P)
    (law : ∀ x ∈ euclidSourceDomain Ω, euclidSourceKernel κ x = confinedLaw (a x))
    {Ent : P → ℝ} {S : ℝ → P → P}
    (cs : ∀ z, Continuous (fun t ↦ S t z))
    (evi : IntegratedEVI (fun x y ↦ confinedProbabilityDist x y ^ 2) Ent S)
    (hE : LowerSemicontinuous Ent)
    (dec : ∀ x, AntitoneOn (fun t ↦ Ent (S t x)) (Ici 0))
    (contr : ∀ r ≥ (0:ℝ), ∀ x y, confinedProbabilityDist (S r x) (S r y) ≤ confinedProbabilityDist x y)
    (sg : ∀ r s, 0 ≤ r → 0 ≤ s → ∀ x, S (r+s) x = S r (S s x))
    {M N C : ℝ} (m0 : 0 ≤ M) (n0 : 0 ≤ N) (c0 : 0 ≤ C)
    (osc : ∀ x y, Ent x-Ent y ≤ M) (eb : ∀ x, ‖Ent x‖ ≤ N)
    {δ : ℝ} (δ0 : 0 < δ) {φ : E → ℝ}
    (φn : ∀ x ∈ euclidSourceDomain Ω, 0 ≤ φ x)
    (φb : ∀ x ∈ euclidSourceDomain Ω, ‖φ x‖ ≤ C)
    (mφ : Measurable φ) (iφ : MemLp φ 2 ℒ)
    {G : E → E} (iG : MemLp G 2 ℒ)
    (dφ : ∀ z : E, weakDirectionalDerivative ℒ (euclidSourceDomain Ω) z φ (directionGrad G z)) :
    ∃ (η : Kernel X Y) (v : E → P) (f : E → ℝ) (H : E → E),
      IsMarkovKernel η ∧ Measurable v ∧ Measurable f ∧ MemLp f 2 ℒ ∧ MemLp H 2 ℒ ∧
      (∀ x ∈ euclidSourceDomain Ω, v x = S (δ+φ x) (a x) ∧
        euclidSourceKernel η x = confinedLaw (v x) ∧ f x = Ent (v x)) ∧
      (∀ z : E, weakDirectionalDerivative ℒ (euclidSourceDomain Ω) z f (directionGrad H z)) ∧
      dirichletEnergy Ω η < ⊤ ∧
      (dirichletEnergy Ω η).toReal+(∫ x in euclidSourceDomain Ω, inner ℝ (G x) (H x)) ≤
        (dirichletEnergy Ω κ).toReal := by
  classical
  let D := euclidSourceDomain Ω
  have oD : IsOpen D := euclidSourceDomain_open oΩ
  obtain ⟨finD,finΩ⟩ := bounded_euclid_and_phase_source_volume oΩ bΩ
  letI : IsFiniteMeasure ((ℒ).restrict D) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  letI : IsFiniteMeasure ((volume : Measure X).restrict Ω) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  letI : MetricSpace P := confinedWassersteinMetric hK neK
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : CompactSpace P := compactSpace_weak_probability
  letI : SecondCountableTopology P := inferInstance
  letI : OpensMeasurableSpace P := compact_probability_opensMeasurable hK neK
  let a₀ : P := ⟨Measure.dirac (⟨neK.choose,neK.choose_spec⟩ : K),inferInstance⟩
  obtain ⟨w,mw,we⟩ := borel_confined_law_on_source oΩ hK a₀ a κ law
  have kw (x : E) (hx : x ∈ D) : euclidSourceKernel κ x = confinedLaw (w x) := by
    rw [we x hx]; exact law x hx
  let v (x : E) := S (max (δ+φ x) 0) (w x)
  have mv : Measurable v :=
    variable_time_confined_law_measurable hK neK cs contr mw (measurable_const.add mφ)
  have hv (x : E) (hx : x ∈ D) : v x = S (δ+φ x) (w x) := by
    unfold v
    rw [max_eq_left (add_nonneg δ0.le (φn x hx))]
  let η := confinedMapKernel v mv
  letI : IsMarkovKernel η := inferInstanceAs (IsMarkovKernel (confinedMapKernel v mv))
  letI : IsFiniteMeasure (phaseMeasure Ω η) := ⟨by
    rw [phaseMeasure,Measure.compProd_apply_univ]
    exact measure_lt_top _ _⟩
  have kv (x : E) (_ : x ∈ D) : euclidSourceKernel η x = confinedLaw (v x) :=
    euclid_confinedMapKernel v mv x
  let f := D.indicator (Ent ∘ v)
  have mf : Measurable f := (hE.measurable.comp mv).indicator oD.measurableSet
  have bf (x : E) (hx : x ∈ D) : f x = Ent (v x) := indicator_of_mem hx _
  have bF (x : E) (hx : x ∈ D) : ‖f x‖ ≤ N := by rw [bf x hx]; exact eb (v x)
  have iF : MemLp f 2 ℒ := by
    apply (memLp_indicator_iff_restrict oD.measurableSet).mpr
    exact MemLp.of_bound (hE.measurable.comp mv).aestronglyMeasurable N (ae_of_all _ fun x ↦ eb (v x))
  have cw : Measurable (fun p : E × E ↦ dist (w p.1) (w p.2)^2) :=
    ((mw.comp measurable_fst).dist (mw.comp measurable_snd)).pow_const _
  have cv : Measurable (fun p : E × E ↦ dist (v p.1) (v p.2)^2) :=
    ((mv.comp measurable_fst).dist (mv.comp measurable_snd)).pow_const _
  obtain ⟨B, bB⟩ := Metric.isBounded_iff.mp (isCompact_univ : IsCompact (univ : Set P)).isBounded
  have B0 (z z' : P) : dist z z' ^ 2 ≤ (max B 0)^2 :=
    pow_le_pow_left₀ dist_nonneg ((bB (mem_univ z) (mem_univ z')).trans (le_max_left _ _)) 2
  have limW := actual_finite_kinetic_nonlocal_limit oΩ bΩ ch finE hK neK w kw
  obtain ⟨H,iH,dF,boundedV,cross⟩ := lmtv_weak_evi_limsup_realizes_entropy_gradient
    oD finD bΩ ch evi hE dec contr sg m0 osc δ0 φn v hv f bf cw cv
    (sq_nonneg (max B 0)) n0 c0 (fun x _ y _ ↦ B0 (w x) (w y))
    (fun x _ y _ ↦ B0 (v x) (v y)) φb bF mφ mf iφ iF iG dφ limW.isBoundedUnder_le
  have finη := dirichletEnergy_finite_iff.mpr
    (finite_kinetic_of_bounded_nonlocal (Nat.succ_pos d) oΩ hK neK v η kv tendsto_id boundedV)
  have limV := actual_finite_kinetic_nonlocal_limit oΩ bΩ ch finη hK neK v kv
  have limV' : limsup (fun t ↦ lmtvDirApprox D t (fun x y ↦ dist (v x) (v y)^2)) (𝓝[>] 0) =
      (dirichletEnergy Ω η).toReal := limV.limsup_eq
  have limW' : limsup (fun t ↦ lmtvDirApprox D t (fun x y ↦ dist (w x) (w y)^2)) (𝓝[>] 0) =
      (dirichletEnergy Ω κ).toReal := limW.limsup_eq
  refine ⟨η,v,f,H,inferInstance,mv,mf,iF,iH,?_,dF,finη,?_⟩
  · intro x hx
    exact ⟨by rw [hv x hx,we x hx],kv x hx,bf x hx⟩
  · rwa [limV',limW'] at cross

#print axioms actual_positive_time_shift_weak_comparison
end
end WassersteinHarmonicMapUniqueness
