import MathProofs.WassersteinSmoothDirichletOrder
import MathProofs.WassersteinSmoothTraceAlgebra
import MathProofs.WassersteinBoundaryRiesz

/-! A probability harmonic measure represents genuine weak harmonic
extensions for all smooth boundary data on a bounded open Euclidean source.
This construction does not assert absolute continuity. -/
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

def SmoothDirichletTrace (Ω : Set E) (r : C(frontier Ω,ℝ)) (v : E → ℝ) : Prop :=
  ∃ (f : E → ℝ) (fs : ContDiff ℝ ∞ f) (fc : HasCompactSupport f) (c : zeroDirichletGraph Ω),
    (∀ x : frontier Ω, r x = f x) ∧ AmbientHarmonicCorrection (smoothAmbientGraph fs fc) c ∧
    HarmonicOnNhd v Ω ∧
    v =ᵐ[(ℒ).restrict Ω] (⇑(ambientCorrectedLift (smoothAmbientGraph fs fc) c).val.1)

theorem SmoothDirichletTrace.add {Ω : Set E} {r s : C(frontier Ω,ℝ)} {v w : E → ℝ}
    (V : SmoothDirichletTrace Ω r v) (W : SmoothDirichletTrace Ω s w) :
    SmoothDirichletTrace Ω (r+s) (v+w) := by
  obtain ⟨f,fs,fc,c,fr,ch,vh,ve⟩ := V
  obtain ⟨g,gs,gc,k,gr,kh,wh,we⟩ := W
  refine ⟨f+g,fs.add gs,fc.add gc,c+k,fun x ↦ by change r x+s x = f x+g x;rw [fr,gr],
    ?_,vh.add wh,?_⟩
  · rw [smoothAmbientGraph_add fs fc gs gc]
    exact ambient_harmonic_correction_add ch kh
  · rw [smoothAmbientGraph_add fs fc gs gc]
    have J := ae_mono (Measure.restrict_le_self (s := Ω))
      (corrected_lift_add_scalar_ae (smoothAmbientGraph fs fc) (smoothAmbientGraph gs gc) c k)
    filter_upwards [ve,we,J] with x hx hy hj
    change v x+w x = _
    rw [hx,hy,hj]

theorem SmoothDirichletTrace.smul {Ω : Set E} {r : C(frontier Ω,ℝ)} {v : E → ℝ}
    (V : SmoothDirichletTrace Ω r v) (t : ℝ) : SmoothDirichletTrace Ω (t • r) (t • v) := by
  obtain ⟨f,fs,fc,c,fr,ch,vh,ve⟩ := V
  refine ⟨t • f,fs.const_smul t,fc.smul_left (f := fun _ ↦ t), t • c,
    fun x ↦ by change t * r x = t * f x; rw [fr], ?_, vh.const_smul, ?_⟩
  · rw [smoothAmbientGraph_smul t fs fc]
    exact ambient_harmonic_correction_smul ch t
  · rw [smoothAmbientGraph_smul t fs fc]
    have J := ae_mono (Measure.restrict_le_self (s := Ω))
      (corrected_lift_smul_scalar_ae (smoothAmbientGraph fs fc) c t)
    filter_upwards [ve,J] with x hx hj
    change t * v x = _
    rw [hx,hj]

theorem SmoothDirichletTrace.bounds {Ω : Set E} {r : C(frontier Ω,ℝ)} {v : E → ℝ}
    (V : SmoothDirichletTrace Ω r v) (oΩ : IsOpen Ω) {R : ℝ} (hR : 0 ≤ R)
    (sub : Ω ⊆ Metric.closedBall 0 R) (hd : 0 < d) {a b : ℝ}
    (bound : ∀ x, a ≤ r x ∧ r x ≤ b) :
    ∀ x ∈ Ω, a ≤ v x ∧ v x ≤ b := by
  obtain ⟨f,fs,fc,c,er,ch,vh,ve⟩ := V
  exact fun x hx ↦ ⟨ambient_harmonic_boundary_lower oΩ hR sub hd fs fc (fun y hy ↦
    (er ⟨y,hy⟩) ▸ (bound ⟨y,hy⟩).1) ch vh ve x hx,
    ambient_harmonic_boundary_upper oΩ hR sub hd fs fc (fun y hy ↦
    (er ⟨y,hy⟩) ▸ (bound ⟨y,hy⟩).2) ch vh ve x hx⟩

theorem SmoothDirichletTrace.unique {Ω : Set E} {r : C(frontier Ω,ℝ)} {v w : E → ℝ}
    (V : SmoothDirichletTrace Ω r v) (W : SmoothDirichletTrace Ω r w)
    (oΩ : IsOpen Ω) {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ Metric.closedBall 0 R)
    (hd : 0 < d) : EqOn v w Ω := by
  have S := V.add (W.smul (-1))
  have bd (x : frontier Ω) : (r + (-1 : ℝ) • r) x = 0 := by
    change r x + (-1 : ℝ) * r x = 0
    ring
  intro x hx
  have H := S.bounds oΩ hR sub hd (a := 0) (b := 0) (fun y ↦ by rw [bd]; exact ⟨le_rfl,le_rfl⟩) x hx
  change 0 ≤ v x + (-1 : ℝ) * w x ∧ v x + (-1 : ℝ) * w x ≤ 0 at H
  linarith [H.1,H.2]

set_option maxHeartbeats 1500000 in
theorem source_boundary_harmonic_probability {Ω : Set E} (oΩ : IsOpen Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ Metric.closedBall 0 R) (hd : 0 < d)
    (x : Ω) :
    ∃ μ : Measure (frontier Ω), IsProbabilityMeasure μ ∧
      ∀ (r : C(frontier Ω,ℝ)) (v : E → ℝ), SmoothDirichletTrace Ω r v →
        (∫ z, r z ∂μ) = v x := by
  have K : IsCompact (frontier Ω) := (isCompact_closedBall (0 : E) R).of_isClosed_subset
    isClosed_frontier (frontier_subset_closure.trans (closure_minimal sub Metric.isClosed_closedBall))
  letI : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp K
  let D := (smoothTraceAlgebra (frontier Ω) K).toSubmodule
  have den : Dense (D : Set C(frontier Ω,ℝ)) := smooth_trace_algebra_dense K
  have one : (1 : C(frontier Ω,ℝ)) ∈ D := (smoothTraceAlgebra _ K).one_mem
  have hex (r : D) : ∃ v, SmoothDirichletTrace Ω r.val v := by
    obtain ⟨f,fs,fc,fr⟩ := r.property
    let u := smoothAmbientGraph fs fc
    obtain ⟨c,hc,_⟩ := euclidean_harmonic_correction hR sub hd u.val.2
    have cc : AmbientHarmonicCorrection u c := fun b ↦ by simpa only [L2.inner_def] using hc b
    obtain ⟨v,vh,ve,_⟩ := ambient_harmonic_correction_classical oΩ cc
    exact ⟨v, f,fs,fc,c,fr,cc,vh,ve⟩
  choose v hv using hex
  have atX (r : D) {w : E → ℝ} (hw : SmoothDirichletTrace Ω r.val w) : v r x = w x :=
    (hv r).unique hw oΩ hR sub hd x.property
  let L : D →ₗ[ℝ] ℝ :=
    { toFun := fun r ↦ v r x
      map_add' := fun r s ↦ atX (r+s) ((hv r).add (hv s))
      map_smul' := fun t r ↦ atX (t • r) ((hv r).smul t) }
  have norm (r : D) : ‖L r‖ ≤ ‖r‖ := by
    have B (y : frontier Ω) : -‖r‖ ≤ r.val y ∧ r.val y ≤ ‖r‖ :=
      abs_le.mp (r.val.norm_coe_le_norm y)
    have H := (hv r).bounds oΩ hR sub hd B x x.property
    exact abs_le.mpr H
  let T := L.mkContinuous 1 (fun r ↦ by simpa using norm r)
  have tn : ‖T‖ ≤ 1 := L.mkContinuous_norm_le zero_le_one (fun r ↦ by simpa using norm r)
  have T1 : T ⟨1,one⟩ = 1 := by
    have hval := (hv ⟨1,one⟩).bounds oΩ hR sub hd (a := 1) (b := 1) (fun _ ↦ ⟨le_rfl,le_rfl⟩) x x.property
    exact le_antisymm hval.2 hval.1
  obtain ⟨μ,μp,rep⟩ := boundary_probability_of_dense_trace_contraction D den one T tn T1
  refine ⟨μ,μp,fun r w hw ↦ ?_⟩
  have inD : r ∈ D := by
    obtain ⟨f,fs,fc,c,fr,_⟩ := hw
    exact ⟨f,fs,fc,fr⟩
  exact (rep ⟨r,inD⟩).trans (atX ⟨r,inD⟩ hw)

theorem source_ambient_harmonic_probability {Ω : Set E} (oΩ : IsOpen Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ Metric.closedBall 0 R) (hd : 0 < d) :
    ∃ hm : Ω → Measure E, (∀ x, IsProbabilityMeasure (hm x)) ∧
      (∀ x, hm x (frontier Ω)ᶜ = 0) ∧
      (∀ (f : E → ℝ) (fs : ContDiff ℝ ∞ f) (fc : HasCompactSupport f)
        (c : zeroDirichletGraph Ω) (v : E → ℝ),
        AmbientHarmonicCorrection (smoothAmbientGraph fs fc) c →
        HarmonicOnNhd v Ω →
        v =ᵐ[(ℒ).restrict Ω] (⇑(ambientCorrectedLift (smoothAmbientGraph fs fc) c).val.1) →
        ∀ x : Ω, v x = ∫ y, f y ∂hm x) := by
  choose μ hμ using fun x : Ω ↦ source_boundary_harmonic_probability oΩ hR sub hd x
  let hm (x : Ω) := (μ x).map Subtype.val
  refine ⟨hm,fun x ↦ ⟨?_⟩,fun x ↦ ?_,fun f fs fc c v hc hv he x ↦ ?_⟩
  · dsimp only [hm]
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ]
    exact (hμ x).1.measure_univ
  · dsimp only [hm]
    rw [Measure.map_apply measurable_subtype_coe isClosed_frontier.measurableSet.compl]
    rw [show (Subtype.val : frontier Ω → E) ⁻¹' (frontier Ω)ᶜ = ∅ from
      eq_empty_iff_forall_notMem.mpr (fun z hz ↦ hz z.property), measure_empty]
  · let r : C(frontier Ω,ℝ) := ⟨fun z ↦ f z, fs.continuous.comp continuous_subtype_val⟩
    have H : SmoothDirichletTrace Ω r v := ⟨f,fs,fc,c,fun _ ↦ rfl,hc,hv,he⟩
    dsimp only [hm]
    rw [integral_map measurable_subtype_coe.aemeasurable fs.continuous.measurable.aestronglyMeasurable]
    exact ((hμ x).2 r v H).symm

#print axioms SmoothDirichletTrace.add
#print axioms SmoothDirichletTrace.smul
#print axioms SmoothDirichletTrace.bounds
#print axioms SmoothDirichletTrace.unique
#print axioms source_boundary_harmonic_probability
#print axioms source_ambient_harmonic_probability
end
end WassersteinHarmonicMapUniqueness
