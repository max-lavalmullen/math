import MathProofs.WassersteinBilipLabelMinima
import MathProofs.WassersteinBoundarySequence

/-! Connecting the actual kinetic minimizers and common boundary trace to the
strong-trace uniqueness argument. The two scalar PDE inputs (entropy comparison
and convergence of its upper envelope on boundary lines) are explicit. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "Z" => (Fin d → ℝ)
local notation "T" => (phaseCoordinatesToEuclidean (d+1))
local notation "ℒ" => (volume : Measure E)

def plaqueFoot {Ω : Set E} (p : InwardBoundaryPlaque Ω) (x : Z) : E :=
  p.A (x,p.g x)

def plaqueRay {Ω : Set E} (p : InwardBoundaryPlaque Ω) (x : Z) (t : ℝ) : E :=
  p.A (x,t+p.g x)

theorem plaqueFoot_measurableEmbedding {Ω : Set E} (p : InwardBoundaryPlaque Ω) :
    MeasurableEmbedding (plaqueFoot p) := by
  let shear : (Z × ℝ) ≃ᵐ (Z × ℝ) :=
    { toFun := fun z ↦ (z.1,z.2+p.g z.1)
      invFun := fun z ↦ (z.1,z.2-p.g z.1)
      left_inv := fun z ↦ Prod.ext rfl (add_sub_cancel_right _ _)
      right_inv := fun z ↦ Prod.ext rfl (sub_add_cancel _ _)
      measurable_toFun := measurable_fst.prodMk (measurable_snd.add (p.mg.comp measurable_fst))
      measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (p.mg.comp measurable_fst)) }
  convert p.A.measurableEmbedding.comp
    (shear.measurableEmbedding.comp (measurableEmbedding_prod_mk_right (0:ℝ))) using 1
  funext x
  change p.A (x,p.g x) = p.A (x,0+p.g x)
  rw [zero_add]

theorem aeforall_surface_of_finset_plaque_aeforall {Ω : Set E}
    (p : frontier Ω → InwardBoundaryPlaque Ω) (S : Finset (frontier Ω))
    (cov : frontier Ω ⊆ ⋃ j ∈ (S : Set (frontier Ω)), (p j).patch) {R : E → Prop}
    (hR : ∀ j ∈ S, ∀ᵐ x ∂(volume : Measure Z).restrict (p j).B, R (plaqueFoot (p j) x)) :
    ∀ᵐ z ∂(μH[(d:ℝ)] : Measure E).restrict (frontier Ω), R z := by
  let σ := (μH[(d:ℝ)] : Measure E).restrict (frontier Ω)
  have cs : σ.restrict (⋃ j ∈ (S : Set (frontier Ω)), (p j).patch) = σ :=
    restrict_eq_self_of_ae_mem ((ae_restrict_mem isClosed_frontier.measurableSet).mono fun _ h ↦ cov h)
  change ∀ᵐ z ∂σ, R z
  rw [← cs]
  apply (ae_restrict_biUnion_finset_iff (fun j ↦ (p j).patch) S _).mpr
  intro j hj
  have ac : (μH[(d:ℝ)] : Measure E).restrict ((p j).patch) ≪
      ((volume : Measure Z).restrict (p j).B).map (plaqueFoot (p j)) := by
    have dim : Module.finrank ℝ Z = d := by simp
    simpa only [dim] using hausdorff_plaque_absolutelyContinuous_map (p j).lip (p j).B
  have m : σ.restrict ((p j).patch) ≤ (μH[(d:ℝ)] : Measure E).restrict ((p j).patch) :=
    Measure.restrict_mono_measure Measure.restrict_le_self _
  exact (m.absolutelyContinuous.trans ac).ae_le
    ((plaqueFoot_measurableEmbedding (p j)).ae_map_iff.mpr (hR j hj))

theorem inward_plaque_phase_aeforall {Ω : Set E} (oΩ : IsOpen Ω)
    (p : InwardBoundaryPlaque Ω) {R : X → Prop}
    (hR : ∀ᵐ x ∂(volume : Measure X).restrict (T ⁻¹' Ω), R x) :
    ∀ᵐ x ∂(volume : Measure Z).restrict p.B,
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 p.T), R ((T).symm (plaqueRay p x t)) := by
  let H (z : Z × ℝ) := plaqueRay p z.1 z.2
  have hp : MeasurePreserving H ((volume : Measure Z).prod (volume : Measure ℝ)) ℒ :=
    p.preserving.comp (graphShear_measurePreserving volume p.mg)
  have hp' := (phase_coordinate_measurePreserving (d:=d+1)).symm (T).toHomeomorph.toMeasurableEquiv
  have m : MeasurableSet (T ⁻¹' Ω) := oΩ.measurableSet.preimage (T).continuous.measurable
  have pulled := (hp'.comp hp).quasiMeasurePreserving.ae ((ae_restrict_iff' m).mp hR)
  have strip : ∀ᵐ z ∂((volume : Measure Z).prod (volume : Measure ℝ)).restrict (p.B ×ˢ Ioc 0 p.T),
      R ((T).symm (H z)) := by
    filter_upwards [ae_mono Measure.restrict_le_self pulled,ae_restrict_mem (p.mB.prod measurableSet_Ioc)]
      with z hz hb
    apply hz
    change T ((T).symm (plaqueRay p z.1 z.2)) ∈ Ω
    rw [(T).apply_symm_apply]
    exact p.inside z.1 hb.1 z.2 hb.2
  rw [← Measure.prod_restrict] at strip
  exact ae_ae_of_ae_prod strip

/-- On a single inward line, metric traces and a common scalar upper bound
supply an actual sequence in the simultaneous full-measure set. -/
theorem laws_eq_ae_of_inward_plaque_entropy {Ω : Set E} {K : Set Y} (hK : IsCompact K)
    {β : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η]
    (kK : ∀ x, κ x Kᶜ = 0) (eK : ∀ x, η x Kᶜ = 0)
    {c : ℝ} (C : ∀ᵐ x ∂(volume : Measure X).restrict (T ⁻¹' Ω), rawSourceLabelStatistic κ η x = c)
    {s : ℝ} (s0 : 0 < s) (z : ℝ → X) (b : ProbabilityMeasure Y)
    (bK : (b : Measure Y) Kᶜ = 0) (bac : (b : Measure Y) ≪ volume)
    (F G : ℝ → Measure Y) (pF : ∀ t, IsProbabilityMeasure (F t))
    (pG : ∀ t, IsProbabilityMeasure (G t))
    (eF : F =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 s)] fun t ↦ κ (z t))
    (eG : G =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 s)] fun t ↦ η (z t))
    (lF : Tendsto (fun t ↦ wassersteinSquared (F t) (b : Measure Y)) (𝓝[Ioc 0 s] 0) (𝓝 0))
    (lG : Tendsto (fun t ↦ wassersteinSquared (G t) (b : Measure Y)) (𝓝[Ioc 0 s] 0) (𝓝 0))
    (u : ℝ → ℝ) (hu : Tendsto u (𝓝[Ioc 0 s] 0) (𝓝 (powerEntropy β (b : Measure Y))))
    (good : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 s),
      rawSourceLabelStatistic κ η (z t) = c ∧ powerEntropy β (κ (z t)) ≤ u t ∧
        powerEntropy β (η (z t)) ≤ u t) :
    ∀ᵐ x ∂(volume : Measure X).restrict (T ⁻¹' Ω), κ x = η x := by
  have incl : Ioo (0:ℝ) s ⊆ Ioc 0 s := fun _ h ↦ ⟨h.1,h.2.le⟩
  have rel : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo 0 s),
      (F t = κ (z t) ∧ G t = η (z t)) ∧
        rawSourceLabelStatistic κ η (z t) = c ∧ powerEntropy β (κ (z t)) ≤ u t ∧
        powerEntropy β (η (z t)) ≤ u t :=
    ae_mono (Measure.restrict_mono_set _ incl) ((eF.and eG).and good)
  obtain ⟨t,ht,lt⟩ := inward_good_sequence s0 rel
  have lt' : Tendsto t atTop (𝓝[Ioc 0 s] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨(tendsto_nhdsWithin_iff.mp lt).1,Eventually.of_forall fun n ↦ incl (ht n).1⟩
  let a (n : ℕ) : ProbabilityMeasure Y := ⟨F (t n),pF _⟩
  let e (n : ℕ) : ProbabilityMeasure Y := ⟨G (t n),pG _⟩
  have aa (n : ℕ) : (a n : Measure Y) = κ (z (t n)) := (ht n).2.1.1
  have ee (n : ℕ) : (e n : Measure Y) = η (z (t n)) := (ht n).2.1.2
  have wa : Tendsto a atTop (𝓝 b) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    exact wassersteinSquared_tendsto_integral_bounded (fun n ↦ F (t n)) (b : Measure Y)
      (pa:=fun n ↦ pF (t n)) (lF.comp lt') f
  have we : Tendsto e atTop (𝓝 b) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    exact wassersteinSquared_tendsto_integral_bounded (fun n ↦ G (t n)) (b : Measure Y)
      (pa:=fun n ↦ pG (t n)) (lG.comp lt') f
  apply same_laws_ae_of_boundary_sequence hβ hβ' κ η C (z ∘ t) (fun n ↦ (ht n).2.2.1)
    b a e aa ee hK bK (fun n ↦ by rw [aa]; exact kK (z (t n)))
    (fun n ↦ by rw [ee]; exact eK (z (t n))) bac wa we (u ∘ t) (hu.comp lt')
  · exact Eventually.of_forall fun n ↦ by rw [aa]; exact (ht n).2.2.2.1
  · exact Eventually.of_forall fun n ↦ by rw [ee]; exact (ht n).2.2.2.2


/-- Conditional uniqueness in the original kinetic-energy problem. No trace
regularity is imposed on the laws other than the shared intrinsic metric trace
and absolute continuity on a set of positive surface measure. The scalar
upper envelope is a separate input: a harmonic Poisson extension in the
manuscript. Its two stated properties are not assumed to follow from the
metric trace. -/
theorem kinetic_uniqueness_of_atlas_entropy_envelope {Ω : Set E}
    (oΩ : IsOpen Ω) (con : IsConnected Ω) (bΩ : Bornology.IsBounded Ω)
    (p : frontier Ω → InwardBoundaryPlaque Ω) (S : Finset (frontier Ω))
    (proj : ∀ j ∈ S, HasLipschitzFaceProjection (p j))
    (ext : ∀ j ∈ S, ∀ x ∈ (p j).B, ∀ t ∈ Ioc 0 (p j).T,
      (p j).A (x,(p j).g x-t) ∉ Ω)
    (cov : frontier Ω ⊆ ⋃ j ∈ (S : Set (frontier Ω)), (p j).patch)
    {K : Set Y} (hn : K.Nonempty) (hK : IsCompact K) (cK : Convex ℝ K)
    {a : E → ProbabilityMeasure Y} (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η]
    (hκ : BilipTraceClass Ω K a κ) (hη : BilipTraceClass Ω K a η)
    (finE : dirichletEnergy (T ⁻¹' Ω) κ < ⊤)
    (mκ : ∀ (σ : Kernel X Y) [IsMarkovKernel σ], BilipTraceClass Ω K a σ →
      dirichletEnergy (T ⁻¹' Ω) κ ≤ dirichletEnergy (T ⁻¹' Ω) σ)
    (mη : ∀ (σ : Kernel X Y) [IsMarkovKernel σ], BilipTraceClass Ω K a σ →
      dirichletEnergy (T ⁻¹' Ω) η ≤ dirichletEnergy (T ⁻¹' Ω) σ)
    (pos : ((μH[(d:ℝ)] : Measure E).restrict (frontier Ω))
      {y | (a y : Measure Y) ≪ volume} ≠ 0)
    {β : ℝ} (hβ : 0 < β) (hβ' : β < 1) (u : E → ℝ)
    (cmp : ∀ᵐ x ∂(volume : Measure X).restrict (T ⁻¹' Ω),
      powerEntropy β (κ x) ≤ u (T x) ∧ powerEntropy β (η x) ≤ u (T x))
    (ul : ∀ j ∈ S, ∀ᵐ x ∂(volume : Measure Z).restrict (p j).B,
        Tendsto (fun t ↦ u (plaqueRay (p j) x t)) (𝓝[Ioc 0 (p j).T] 0)
          (𝓝 (powerEntropy β (a (plaqueFoot (p j) x) : Measure Y)))) :
    ∀ᵐ x ∂(volume : Measure X).restrict (T ⁻¹' Ω), κ x = η x := by
  classical
  obtain ⟨c,C⟩ := raw_source_label_constant_of_bilip_trace_minima
    oΩ con bΩ hn hK cK κ η hκ hη finE mκ mη
  let Good (y : E) := (a y : Measure Y) ≪ volume
  have pick : ∃ j ∈ S, ¬ (∀ᵐ x ∂(volume : Measure Z).restrict (p j).B, ¬Good (plaqueFoot (p j) x)) := by
    by_contra h
    have each (j) (hj : j ∈ S) : ∀ᵐ x ∂(volume : Measure Z).restrict (p j).B,
        ¬Good (plaqueFoot (p j) x) := not_not.mp (fun e ↦ h ⟨j,hj,e⟩)
    have H : ∀ᵐ y ∂((μH[(d:ℝ)] : Measure E).restrict (frontier Ω)), ¬Good y :=
      aeforall_surface_of_finset_plaque_aeforall p S cov each
    exact pos (by simpa only [Good,not_not,ae_iff] using H)
  obtain ⟨j,hj,jGood⟩ := pick
  let J := p j
  have both := inward_plaque_phase_aeforall oΩ J (C.and cmp)
  have supported (x : Z) (F : ℝ → Measure Y) (pF : ∀ t, IsProbabilityMeasure (F t))
      (eF : F =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 J.T)]
        fun t ↦ κ ((T).symm (plaqueRay J x t)))
      (lF : Tendsto (fun t ↦ wassersteinSquared (F t) (a (plaqueFoot J x) : Measure Y))
        (𝓝[Ioc 0 J.T] 0) (𝓝 0)) : (a (plaqueFoot J x) : Measure Y) Kᶜ = 0 := by
    letI : ∀ t, IsProbabilityMeasure (F t) := pF
    exact inward_wasserstein_endpoint_supported J.Tpos hK.isClosed
      (eF.mono fun t ht ↦ ht ▸ hκ.1 ((T).symm (plaqueRay J x t))) lF
  by_contra hfail
  apply jGood
  filter_upwards [both,hκ.2 J (proj j hj) (ext j hj),hη.2 J (proj j hj) (ext j hj),ul j hj]
    with x hx ⟨F,pF,eF,lF⟩ ⟨G,pG,eG,lG⟩ ux xb
  apply hfail
  let z (t : ℝ) := (T).symm (plaqueRay J x t)
  have tcmp : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 J.T),
      rawSourceLabelStatistic κ η (z t) = c ∧ powerEntropy β (κ (z t)) ≤ u (plaqueRay J x t) ∧
        powerEntropy β (η (z t)) ≤ u (plaqueRay J x t) := by
    filter_upwards [hx] with t ht
    simpa only [z,(T).apply_symm_apply] using ht
  exact laws_eq_ae_of_inward_plaque_entropy hK hβ hβ' κ η hκ.1 hη.1 C J.Tpos z
    (a (plaqueFoot J x)) (supported x F pF eF lF) xb F G pF pG eF eG lF lG _ ux tcmp

#print axioms plaqueFoot_measurableEmbedding
#print axioms aeforall_surface_of_finset_plaque_aeforall
#print axioms inward_plaque_phase_aeforall
#print axioms laws_eq_ae_of_inward_plaque_entropy
#print axioms kinetic_uniqueness_of_atlas_entropy_envelope
end
end WassersteinHarmonicMapUniqueness
