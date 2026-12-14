import MathProofs.WassersteinCanonicalExteriorGeometric
import MathProofs.WassersteinBallBoundaryWeakLimit
import MathProofs.WassersteinHarmonicBorelLaplacian

/-! On the actual Lipschitz source the canonical weak-lift measure
converges weakly to the Dirac mass at every boundary point through
arbitrary interior approaches. This concerns continuous data and
does not assert the almost-everywhere bounded Borel limit. -/
open MeasureTheory Set Filter Metric ProbabilityTheory InnerProductSpace
open scoped Topology ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

set_option maxHeartbeats 1500000 in
theorem canonical_rigid_boundary_weak_dirac {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    {I : Type*} {l : Filter I} (p : frontier Ω) (a : I → Ω)
    (ha : Tendsto (fun i ↦ (a i:E)) l (𝓝 (p:E))) :
    Tendsto (fun i ↦ (⟨κ (a i),inferInstance⟩ : ProbabilityMeasure (frontier Ω))) l
      (@nhds (ProbabilityMeasure (frontier Ω)) inferInstance ⟨Measure.dirac p,Measure.dirac.isProbabilityMeasure⟩) := by
  obtain ⟨ρ,hρ,r₀,r₀0,decay⟩ := canonical_rigid_exterior_geometric_decay oΩ bΩ ch hR sub κ rep
  have K : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier (bΩ.closure.subset frontier_subset_closure)
  letI : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp K
  apply probability_tendsto_dirac_of_vanishing_tails _ p
  intro δ δ0
  let r := min δ r₀ / 2
  have r0 : 0 < r := half_pos (lt_min δ0 r₀0)
  have rδ : r < δ := by dsimp [r]; linarith [min_le_left δ r₀]
  have rr₀ : r < r₀ := by dsimp [r]; linarith [min_le_right δ r₀]
  let J : Set E := (closedBall (p:E) r)ᶜ
  have mJ : MeasurableSet J := isClosed_closedBall.measurableSet.compl
  have sj : {z : frontier Ω | δ ≤ dist z p} ⊆ (Subtype.val : frontier Ω → E) ⁻¹' J := by
    intro z hz
    change ¬ dist (z:E) (p:E) ≤ r
    have hz' : δ ≤ dist (z:E) (p:E) := hz
    linarith
  rw [Metric.tendsto_nhds]
  intro ε ε0
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).eventually
    (Iio_mem_nhds ε0)).exists
  have rad : 0 < r/(2*8^n) := by positivity
  filter_upwards [(Metric.tendsto_nhds.mp ha) _ rad] with i hi
  change dist ((κ (a i)).real {z : frontier Ω | δ ≤ dist z p}) 0 < ε
  rw [dist_zero_right,Real.norm_of_nonneg measureReal_nonneg]
  have comp := measureReal_mono (μ:=κ (a i)) sj
  have e : (κ (a i)).real ((Subtype.val : frontier Ω → E) ⁻¹' J) =
      (ambientHarmonicFiber κ (a i)).real J := by
    unfold Measure.real ambientHarmonicFiber
    rw [Measure.map_apply measurable_subtype_coe mJ]
  rw [e] at comp
  exact (comp.trans (decay p p.property r ⟨r0,rr₀⟩ n (a i) hi.le)).trans_lt hn

theorem canonical_rigid_classical_continuous_dirichlet {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (f : C(frontier Ω,ℝ)) :
    HarmonicOnNhd (harmonicBorelExtension κ (⇑f)) Ω ∧
      ∀ (p : frontier Ω) {I : Type*} {l : Filter I} (a : I → Ω),
        Tendsto (fun i ↦ (a i:E)) l (𝓝 (p:E)) →
        Tendsto (fun i ↦ harmonicBorelExtension κ (⇑f) (a i)) l (𝓝 (f p)) := by
  have K : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier (bΩ.closure.subset frontier_subset_closure)
  letI : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp K
  refine ⟨harmonicBorelExtension_harmonicOnNhd oΩ hR sub (Nat.succ_pos d) κ rep
    f.continuous.measurable (norm_nonneg f) f.norm_coe_le_norm,?_⟩
  intro p I l a ha
  let fB : BoundedContinuousFunction (frontier Ω) ℝ :=
    ⟨f,⟨2*‖f‖,fun x y ↦ by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans ((add_le_add (f.norm_coe_le_norm x)
        (f.norm_coe_le_norm y)).trans_eq (by ring))⟩⟩
  have q := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (canonical_rigid_boundary_weak_dirac oΩ bΩ ch hR sub κ rep p a ha) fB
  change Tendsto (fun i ↦ ∫ z, f z ∂κ (a i)) l (𝓝 (∫ z, f z ∂Measure.dirac p)) at q
  rw [show (∫ z, f z ∂Measure.dirac p) = f p from integral_dirac _ _] at q
  refine q.congr' (Eventually.of_forall fun i ↦ ?_)
  change (∫ z, f z ∂κ (a i)) = harmonicBorelExtension κ (⇑f) (a i:E)
  unfold harmonicBorelExtension
  rw [dif_pos (a i).property]

#print axioms canonical_rigid_boundary_weak_dirac
#print axioms canonical_rigid_classical_continuous_dirichlet
end
end WassersteinHarmonicMapUniqueness
