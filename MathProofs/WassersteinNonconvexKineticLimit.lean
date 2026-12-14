import MathProofs.WassersteinLiftedChordCost
import MathProofs.WassersteinLiftedCollarIntegral
import MathProofs.WassersteinFiniteLiftedCollar
import MathProofs.WassersteinKineticChordNormalization
import MathProofs.WassersteinKineticRemainderScale

/-! The nonconvex chart detours contribute vanishing kinetic mass. The
good-pair coefficient is unchanged from the convex comparison. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 2400000
variable {d q : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "P" => Phase (d+1) q
local notation "T" => phaseCoordinatesToEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)
local notation "V" => Measure.restrict ℒ (sourceBall (d+1))
local notation "M" => Measure.prod ℒ V

theorem collar_integral_scaled_tendsto {Ω : Set E} (oΩ : IsOpen Ω)
    {f : E → ℝ} (ifΩ : Integrable f ((ℒ).restrict Ω))
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ ∫ x in chordCollar Ω (c*t), f x ∂ℒ)
      (𝓝[>] 0) (𝓝 0) := by
  have H := shrinking_chord_collar_integral ((ℒ).restrict Ω) ifΩ measurable_id oΩ
  have D : Tendsto (fun t : ℝ ↦ c*t) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : Continuous (fun t : ℝ ↦ c*t) := continuous_const.mul continuous_id
      simpa only [mul_zero] using (h.continuousAt (x:=0)).mono_left
        (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    · filter_upwards [(self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0)] with t ht
      exact mul_pos hc ht
  refine (H.comp D).congr (fun t ↦ ?_)
  change (∫ x in chordCollar Ω (c*t), f x ∂(ℒ).restrict Ω) = _
  have incl : chordCollar Ω (c*t) ⊆ Ω := inter_subset_left
  rw [Measure.restrict_restrict_of_subset incl]

theorem actual_nonconvex_remainder {Ω : Set X} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded (euclidSourceDomain Ω))
    (ch : HasRigidLipschitzBoundaryCharts (euclidSourceDomain Ω))
    {κ : Kernel X Y} [IsMarkovKernel κ]
    [IsFiniteMeasure ((ℒ).restrict (euclidSourceDomain Ω))]
    {v : Fin (d+1) → P → Y} (hv : AdmissibleVelocity Ω κ v) (mv : ∀ i, Measurable (v i))
    {K : Set Y} (hK : IsCompact K) (neK : K.Nonempty)
    (a : E → ProbabilityMeasure K)
    (matchLaw : ∀ x ∈ euclidSourceDomain Ω, euclidSourceKernel κ x = confinedLaw (a x)) :
    ∃ B : ℝ → ℝ, Tendsto B (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ r : E×E → ℝ,
        Integrable r (dualPairMeasure (euclidSourceDomain Ω)) ∧
        (∫ p, r p ∂dualPairMeasure (euclidSourceDomain Ω)) ≤ B t ∧
        (∀ᵐ p ∂dualPairMeasure (euclidSourceDomain Ω),
          metricDualPair (euclidSourceDomain Ω) t
              (fun x z ↦ confinedProbabilityDist (a x) (a (x+t • z))^2) p ≤
            t^2*(chordAverage (euclidSourceDomain Ω) κ v t p.1 p.2+r p)) := by
  classical
  let S := euclidSourceDomain Ω
  have oS : IsOpen S := euclidSourceDomain_open oΩ
  have H : AdmissibleVelocity ((T) ⁻¹' S) κ v := by
    have eq : ((T) ⁻¹' S) = Ω := by
      ext x
      change (T).symm ((T) x) ∈ Ω ↔ x ∈ Ω
      rw [(T).symm_apply_apply]
    simpa only [eq] using hv
  let f := chordTrace κ v
  have nf (x : E) : 0 ≤ f x := integral_nonneg (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  obtain ⟨iTr,dom⟩ := chord_trace_action_ae oΩ.measurableSet hv mv
  obtain ⟨s,b,δ,e,pos,cov,charts⟩ := finite_buffered_lift_cover oS bΩ ch
  let U (j : frontier S) := Metric.ball j.val (b j)
  let R (t : ℝ) (j : frontier S) := liftedRemainder S (U j) (e j) t f
  let B (t : ℝ) (j : frontier S) := 3*(‖e j‖^2+1+‖e j‖^2)*(V univ).toReal*
    (∫ x in chordCollar S ((‖e j‖+2)*t), f x ∂ℒ)
  refine ⟨fun t ↦ ∑ j ∈ s, B t j, ?_,?_⟩
  · have h (j : frontier S) : Tendsto (fun t ↦ B t j) (𝓝[>] 0) (𝓝 0) := by
      let C := 3*(‖e j‖^2+1+‖e j‖^2)*(V univ).toReal
      have KC : Tendsto (fun _ : ℝ ↦ C) (𝓝[>] 0) (𝓝 C) := tendsto_const_nhds
      simpa only [B,C,mul_zero] using KC.mul
        (collar_integral_scaled_tendsto oS iTr (c:=‖e j‖+2) (by positivity))
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum s (fun j _ ↦ h j)
  have tiny : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j ∈ s, t ≤ δ j := by
    rw [eventually_all_finset]
    intro j _
    have h : ∀ᶠ t : ℝ in 𝓝[>] 0, t < δ j := nhdsWithin_le_nhds (gt_mem_nhds (pos j).2)
    exact h.mono fun _ hh ↦ hh.le
  filter_upwards [tiny,cov,(self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0)] with t ht cover t0
  have sub : dualPairMeasure S ≤ M := by
    change ((ℒ).restrict S).prod V ≤ _
    rw [Measure.restrict_prod_eq_prod_univ]
    exact Measure.restrict_le_self
  haveI : IsFiniteMeasure V := ⟨by rw [Measure.restrict_apply_univ]; exact (sourceBall_compact _).measure_lt_top⟩
  have lifted (j : frontier S) (hj : j ∈ s) (p : E×E) (hp : p ∈ liftedPairs S (U j) t) :
      straightInterior S p.1 (t • e j) ∧ straightInterior S (p.1+t • e j) (t • p.2) ∧
      straightInterior S (p.1+t • p.2) (t • e j) :=
    charts j t0.le (ht j hj) hp.2.1
      (by have En : p.2 ∈ sourceBall (d+1) := hp.2.2.1
          simpa only [sourceBall,Metric.mem_closedBall,dist_zero_right] using En)
      hp.1.1 hp.2.2.2
  have L (j : frontier S) (hj : j ∈ s) :=
    liftedRemainder_bound oS Metric.isOpen_ball.measurableSet mv iTr dom t0 (e j) (U:=U j)
      (lifted j hj) (cost:=fun p ↦ confinedProbabilityDist (a p.1) (a (p.1+t • p.2))^2)
      ((actual_lifted_three_chord_cost oS bΩ ch H mv hK neK a matchLaw V t0 (e j)).mono
        fun p hp hD ↦ hp (lifted j hj p hD).1 (lifted j hj p hD).2.1 (lifted j hj p hD).2.2)
  let r (p : E×E) := ∑ j ∈ s, R t j p
  have nr (p : E×E) : 0 ≤ r p :=
    Finset.sum_nonneg fun _ _ ↦ liftedRemainder_nonneg nf _
  have ir : Integrable r M := integrable_finset_sum s fun j hj ↦ (L j hj).1
  refine ⟨r,ir.mono_measure sub,?_ ,?_⟩
  · refine (integral_mono_measure sub (ae_of_all _ nr) ir).trans ?_
    change (∫ p, ∑ j ∈ s, R t j p ∂M) ≤ _
    rw [integral_finset_sum s (fun j hj ↦ (L j hj).1)]
    exact Finset.sum_le_sum fun j hj ↦ (L j hj).2.1
  · let Q := metricDualPair S t (fun x z ↦ confinedProbabilityDist (a x) (a (x+t • z))^2)
    apply interior_and_collar_pointwise_upper t0.le (fun p ↦ chordAverage_nonneg S κ v t p.1 p.2) nr
      (Q:=Q) _ _ oS.measurableSet
    · have G := actual_interior_chord_metricDualPair oΩ bΩ ch hv mv hK neK a matchLaw t0
      simpa only [Q,S,chordAverage,chordAction_eq_two_dualPenalty] using G
    · haveI : IsFiniteMeasure V := ⟨by rw [Measure.restrict_apply_univ]; exact (sourceBall_compact _).measure_lt_top⟩
      have D : ∀ᵐ p ∂dualPairMeasure S, p.2 ∈ sourceBall (d+1) :=
        (Measure.quasiMeasurePreserving_snd (μ:=(ℒ).restrict S) (ν:=V)).ae
          (ae_restrict_mem (sourceBall_compact _).measurableSet)
      have A : ∀ᵐ p ∂dualPairMeasure S, ∀ j ∈ s, p ∈ liftedPairs S (U j) t →
          confinedProbabilityDist (a p.1) (a (p.1+t • p.2))^2 ≤ t^2*R t j p := by
        rw [eventually_all_finset]
        exact fun j hj ↦ ae_mono sub (L j hj).2.2
      filter_upwards [D,A] with p hz hj hx hn
      by_cases he : p.1+t • p.2 ∈ S
      · have hmem := cover hx
        obtain ⟨j,hjS⟩ := mem_iUnion.mp hmem
        obtain ⟨hs,hU⟩ := mem_iUnion.mp hjS
        change metricDualPair S t (fun x z ↦ confinedProbabilityDist (a x) (a (x+t • z))^2) p ≤ _
        rw [metricDualPair,indicator_of_mem he]
        exact (hj j hs ⟨hx,hU,hz,he⟩).trans (mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f:=fun j ↦ R t j p)
            (fun i _ ↦ liftedRemainder_nonneg nf _) hs) (sq_nonneg _))
      · change metricDualPair S t (fun x z ↦ confinedProbabilityDist (a x) (a (x+t • z))^2) p ≤ _
        rw [metricDualPair,indicator_of_notMem he]
        exact mul_nonneg (sq_nonneg _) (nr p)

theorem actual_nonconvex_nonlocal_limit {Ω : Set X} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded (euclidSourceDomain Ω))
    (ch : HasRigidLipschitzBoundaryCharts (euclidSourceDomain Ω))
    {κ : Kernel X Y} [IsMarkovKernel κ]
    [IsFiniteMeasure ((ℒ).restrict (euclidSourceDomain Ω))]
    [IsFiniteMeasure (phaseMeasure Ω κ)]
    {v : Fin (d+1) → P → Y} (hv : AdmissibleVelocity Ω κ v) (mv : ∀ i, Measurable (v i))
    (hmin : kineticAction Ω κ v = dirichletEnergy Ω κ)
    {K : Set Y} (hK : IsCompact K) (neK : K.Nonempty)
    (a : E → ProbabilityMeasure K)
    (matchLaw : ∀ x ∈ euclidSourceDomain Ω, euclidSourceKernel κ x = confinedLaw (a x)) :
    Tendsto (fun t : ℝ ↦ lmtvDirApprox (euclidSourceDomain Ω) t
      (fun x y ↦ confinedProbabilityDist (a x) (a y)^2)) (𝓝[>] 0)
      (𝓝 (dirichletEnergy Ω κ).toReal) := by
  let S := euclidSourceDomain Ω
  let μ := euclidSourceKernel κ
  let G := euclidVelocity v
  let c (x y : E) := confinedProbabilityDist (a x) (a y)^2
  haveI : IsMarkovKernel μ := inferInstanceAs
    (IsMarkovKernel (κ.comap (EuclideanSpace.measurableEquiv (Fin (d+1)))
      (EuclideanSpace.measurableEquiv (Fin (d+1))).measurable))
  have mS := (euclidSourceDomain_open oΩ).measurableSet
  have hd : 0 < d+1 := Nat.succ_pos _
  obtain ⟨B,B0,step⟩ := actual_nonconvex_remainder oΩ bΩ ch hv mv hK neK a matchLaw
  have B0' : Tendsto (fun t ↦ B t / (2*lmtvCd (d+1))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [div_eq_mul_inv,zero_mul] using B0.mul_const ((2*lmtvCd (d+1))⁻¹)
  apply euclid_nonlocal_limit_from_asymptotic_upper hd oΩ hK neK a κ matchLaw tendsto_id B0'
  obtain ⟨iG,eA⟩ := euclidVelocity_action oΩ.measurableSet hv mv
  obtain ⟨iD,mN,iN⟩ := directional_action_integrability (S:=S) μ G (euclidVelocity_measurable mv) iG
  filter_upwards [step,(self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0)] with t hz ht
  obtain ⟨r,ir,br,hr⟩ := hz
  have iQ : Integrable (metricDualPair S t (fun x z ↦ c x (x+t • z))) (dualPairMeasure S) :=
    confined_pair_integrable_of_matching_kernel mS hK neK μ a matchLaw t
  have Z := lmtv_dir_upper_from_kinetic_with_remainder (Ω:=S) (S:=S) mS mS hd μ G mN iN iD c ht iQ ir
    (by simpa only [S,c,μ,G,chordAverage,chordAction_eq_two_dualPenalty] using hr)
  let J : ℝ := (∫ p, ∑ i, ‖G p i‖^2 ∂((ℒ).restrict S).compProd μ)/2
  have nn : 0 ≤ J :=
    div_nonneg (integral_nonneg (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (by norm_num)
  have jEq : J = (dirichletEnergy Ω κ).toReal := by
    have h : kineticAction Ω κ v = ENNReal.ofReal J := eA
    rw [← hmin,h,ENNReal.toReal_ofReal nn]
  change lmtvDirApprox S t c ≤ _
  rw [← jEq]
  exact Z.trans (add_le_add_left (div_le_div_of_nonneg_right br
    (mul_nonneg (by norm_num) (lmtvCd_pos hd).le)) _)

theorem bounded_euclid_and_phase_source_volume {Ω : Set X} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded (euclidSourceDomain Ω)) :
    ℒ (euclidSourceDomain Ω) < ⊤ ∧ (volume : Measure X) Ω < ⊤ := by
  let S := euclidSourceDomain Ω
  have bS : IsCompact (closure S) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure bΩ.closure
  have finS : ℒ S < ⊤ := (measure_mono subset_closure).trans_lt bS.measure_lt_top
  have finΩ : (volume : Measure X) Ω < ⊤ := by
    have J := euclidSource_restrict_map oΩ.measurableSet
    have J' := congrArg (fun μ : Measure X ↦ μ univ) J
    simp only [Measure.map_apply (EuclideanSpace.measurableEquiv (Fin (d+1))).measurable MeasurableSet.univ,
      preimage_univ,Measure.restrict_apply_univ] at J'
    exact J' ▸ finS
  exact ⟨finS,finΩ⟩

theorem actual_finite_kinetic_nonlocal_limit {Ω : Set X} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded (euclidSourceDomain Ω))
    (ch : HasRigidLipschitzBoundaryCharts (euclidSourceDomain Ω))
    {κ : Kernel X Y} [IsMarkovKernel κ]
    (finE : dirichletEnergy Ω κ < ⊤)
    {K : Set Y} (hK : IsCompact K) (neK : K.Nonempty)
    (a : E → ProbabilityMeasure K)
    (matchLaw : ∀ x ∈ euclidSourceDomain Ω, euclidSourceKernel κ x = confinedLaw (a x)) :
    Tendsto (fun t : ℝ ↦ lmtvDirApprox (euclidSourceDomain Ω) t
      (fun x y ↦ confinedProbabilityDist (a x) (a y)^2)) (𝓝[>] 0)
      (𝓝 (dirichletEnergy Ω κ).toReal) := by
  obtain ⟨finS,finΩ⟩ := bounded_euclid_and_phase_source_volume oΩ bΩ
  haveI : IsFiniteMeasure ((ℒ).restrict (euclidSourceDomain Ω)) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  haveI : IsFiniteMeasure ((volume : Measure X).restrict Ω) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  haveI : IsFiniteMeasure (phaseMeasure Ω κ) := ⟨by
    rw [phaseMeasure,Measure.compProd_apply_univ]
    exact measure_lt_top _ _⟩
  obtain ⟨v,hv,hmin,_⟩ := kineticAction_has_minimizer_markov Ω κ finΩ finE
  obtain ⟨w,mw,hw,eq⟩ := admissible_velocity_measurable_version hv
  exact actual_nonconvex_nonlocal_limit oΩ bΩ ch hw mw (eq.trans hmin.symm) hK neK a matchLaw

#print axioms bounded_euclid_and_phase_source_volume
#print axioms actual_finite_kinetic_nonlocal_limit
#print axioms collar_integral_scaled_tendsto
#print axioms actual_nonconvex_remainder
#print axioms actual_nonconvex_nonlocal_limit
end
end WassersteinHarmonicMapUniqueness
