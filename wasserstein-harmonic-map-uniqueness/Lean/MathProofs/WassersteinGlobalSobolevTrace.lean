import MathProofs.WassersteinHausdorffTraceAssembly
import MathProofs.WassersteinRigidBoundaryAtlas
import MathProofs.WassersteinBoundedChartTraceApprox

/-! The intrinsic graph traces of a bounded weak Sobolev function assemble
to an actual measurable Hausdorff-surface boundary trace. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology ContDiff ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => (Fin d → ℝ)
local notation "ℒ" => (volume : Measure E)
local notation "A₀" => (zeroDirichletGraph (Set.univ : Set E))

def sourceSurface (Ω : Set E) : Measure E := (μH[(d:ℝ)] : Measure E).restrict (frontier Ω)

set_option maxHeartbeats 1600000 in
theorem bounded_weak_global_sobolev_trace {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {f : E → ℝ} {G : E → E} (mf : MemLp f 2 ℒ) (mg : MemLp G 2 ℒ)
    (weak : ∀ z, weakDirectionalDerivative ℒ Ω z f (directionGrad G z))
    {M : ℝ} (hM : 0 ≤ M) (bf : ∀ᵐ x ∂(ℒ).restrict Ω, ‖f x‖ ≤ M) :
    ∃ (w : A₀) (a : ℕ → E → ℝ)
      (hs : ∀ n, ContDiff ℝ ∞ (a n)) (hc : ∀ n, HasCompactSupport (a n))
      (p : frontier Ω → InwardBoundaryPlaque Ω) (s : Finset (frontier Ω))
      (k : ℕ → ℕ) (b : E → ℝ),
      (⇑w.val.1) =ᵐ[(ℒ).restrict Ω] f ∧ (⇑w.val.2) =ᵐ[(ℒ).restrict Ω] G ∧
      (∀ n x, ‖a n x‖ ≤ M+1) ∧
      Tendsto (fun n ↦ smoothGraphPair (hs n) (hc n)) atTop (𝓝 w.val) ∧
      frontier Ω ⊆ (⋃ j ∈ (s : Set (frontier Ω)), (p j).patch) ∧
      StrictMono k ∧ Measurable b ∧
      (∀ᵐ x ∂sourceSurface Ω, ‖b x‖ ≤ M) ∧
      (∀ᵐ x ∂sourceSurface Ω, Tendsto (fun n ↦ a (k n) x) atTop (𝓝 (b x))) ∧
      ∀ j ∈ s, ∃ v : Lp ℝ 2 (volume.restrict (p j).B),
        (fun x ↦ b ((p j).A (x,(p j).g x))) =ᵐ[volume.restrict (p j).B] (⇑v) ∧
        ChartStripTrace (p j).T (fun z ↦ f ((p j).A (z.1,z.2+(p j).g z.1))) v := by
  obtain ⟨w,a,hs,hc,ew,eg,ba,T⟩ := local_lipschitz_bounded_smooth_approximation oΩ bΩ ch mf mg weak hM bf
  obtain ⟨p,s,cover⟩ := finite_inward_boundary_plaque_cover oΩ bΩ ch
  let Q (j : frontier Ω) (x : X) : E := (p j).A (x,(p j).g x)
  let B (j : frontier Ω) := (p j).B
  let μ (j : frontier Ω) := (volume : Measure X).restrict (B j)
  choose v ma bma L tr vb using fun j : frontier Ω ↦
    ambient_smooth_sequence_chart_trace_local oΩ w ew bf hs hc ba T
      (p j).preserving (p j).line (p j).mg (p j).mB (p j).Tpos (p j).inside
  have L' (j : frontier Ω) :
      TendstoInMeasure (μ j) (fun n ↦ a n ∘ Q j) atTop (⇑(v j)) := by
    apply TendstoInMeasure.congr_left _ (tendstoInMeasure_of_tendsto_Lp (L j))
    intro n
    exact (ma j n).coeFn_toLp
  obtain ⟨k,b,hk,mb,agree,ae⟩ := finite_lipschitz_plaque_trace_assembly s (frontier Ω)
    isClosed_frontier.measurableSet Q B (fun j ↦ (p j).K) (fun j _ ↦ (p j).lip) cover
    (fun n ↦ (hs n).continuous.measurable) (fun j _ ↦ L' j)
  have rank : (Module.finrank ℝ X : ℝ) = d := by
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  rw [rank] at ae
  have bounds : ∀ᵐ x ∂sourceSurface Ω, ‖b x‖ ≤ M := by
    let σ := sourceSurface Ω
    have sigma : σ.restrict (⋃ j ∈ (s : Set (frontier Ω)), (p j).patch) = σ := by
      apply restrict_eq_self_of_ae_mem
      exact (ae_restrict_mem isClosed_frontier.measurableSet).mono fun _ h ↦ cover h
    change ∀ᵐ x ∂σ, _
    rw [← sigma]
    apply (ae_restrict_biUnion_finset_iff (fun j ↦ (p j).patch) s _).2
    intro j hj
    have ac : σ.restrict (p j).patch ≪ (μ j).map (Q j) := by
      have L := hausdorff_plaque_absolutelyContinuous_map (p j).lip (B j)
      rw [rank] at L
      exact (Measure.restrict_mono_measure Measure.restrict_le_self _).absolutelyContinuous.trans L
    apply ac.ae_le
    apply (ae_map_iff (p j).lip.continuous.measurable.aemeasurable
      (measurableSet_le mb.norm measurable_const)).2
    filter_upwards [agree j hj,vb j] with x h e
    change b (Q j x) = v j x at h
    rwa [h]
  exact ⟨w,a,hs,hc,p,s,k,b,ew,eg,ba,T,cover,hk,mb,bounds,ae,fun j hj ↦ ⟨v j,agree j hj,tr j⟩⟩

theorem source_surface_ae_of_on_plaques {Ω : Set E}
    (p : frontier Ω → InwardBoundaryPlaque Ω) (s : Finset (frontier Ω))
    (cover : frontier Ω ⊆ ⋃ j ∈ (s : Set (frontier Ω)), (p j).patch)
    {P : E → Prop} (mP : MeasurableSet {x | P x})
    (onPlaques : ∀ j ∈ s, ∀ᵐ x ∂volume.restrict (p j).B, P ((p j).A (x,(p j).g x))) :
    ∀ᵐ x ∂sourceSurface Ω, P x := by
  let σ := sourceSurface Ω
  have sigma : σ.restrict (⋃ j ∈ (s : Set (frontier Ω)), (p j).patch) = σ := by
    apply restrict_eq_self_of_ae_mem
    exact (ae_restrict_mem isClosed_frontier.measurableSet).mono fun _ h ↦ cover h
  have rank : (Module.finrank ℝ X : ℝ) = d := by
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  change ∀ᵐ x ∂σ, P x
  rw [← sigma]
  apply (ae_restrict_biUnion_finset_iff (fun j ↦ (p j).patch) s P).2
  intro j hj
  have h := hausdorff_plaque_absolutelyContinuous_map (p j).lip (p j).B
  rw [rank] at h
  have ac := (Measure.restrict_mono_measure (Measure.restrict_le_self
    (μ := (μH[(d:ℝ)] : Measure E)) (s := frontier Ω)) (p j).patch).absolutelyContinuous.trans h
  exact ac.ae_le ((ae_map_iff (p j).lip.continuous.measurable.aemeasurable mP).2 (onPlaques j hj))

theorem source_surface_trace_unique_on_cover {Ω : Set E}
    (p : frontier Ω → InwardBoundaryPlaque Ω) (s : Finset (frontier Ω))
    (cover : frontier Ω ⊆ ⋃ j ∈ (s : Set (frontier Ω)), (p j).patch)
    {f b c : E → ℝ} (mb : Measurable b) (mc : Measurable c)
    (tr : ∀ j ∈ s, ∃ v w : Lp ℝ 2 (volume.restrict (p j).B),
      (fun x ↦ b ((p j).A (x,(p j).g x))) =ᵐ[volume.restrict (p j).B] (⇑v) ∧
      (fun x ↦ c ((p j).A (x,(p j).g x))) =ᵐ[volume.restrict (p j).B] (⇑w) ∧
      ChartStripTrace (p j).T (fun z ↦ f ((p j).A (z.1,z.2+(p j).g z.1))) v ∧
      ChartStripTrace (p j).T (fun z ↦ f ((p j).A (z.1,z.2+(p j).g z.1))) w) :
    b =ᵐ[sourceSurface Ω] c := by
  apply source_surface_ae_of_on_plaques p s cover (measurableSet_eq_fun mb mc)
  intro j hj
  obtain ⟨v,w,eb,ec,tv,tw⟩ := tr j hj
  rw [ChartStripTrace.unique (p j).Tpos tv tw] at eb
  exact eb.trans ec.symm

#print axioms source_surface_ae_of_on_plaques
#print axioms source_surface_trace_unique_on_cover
#print axioms bounded_weak_global_sobolev_trace
end
end WassersteinHarmonicMapUniqueness
