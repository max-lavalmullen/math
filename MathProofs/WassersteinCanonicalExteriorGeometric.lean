import MathProofs.WassersteinBoundaryOneStep
import MathProofs.WassersteinCanonicalPoissonRep
import MathProofs.WassersteinBoundaryContractionIteration

/-! Actual far-cap decay for the canonical weak-lift harmonic measure
of a rigid bounded Lipschitz source. Smooth upper cutoffs for the cap
complement avoid any unproved comparison for discontinuous data. -/
open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped ContDiff Topology ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

set_option maxHeartbeats 2500000 in
theorem canonical_rigid_exterior_geometric_decay {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ) :
    ∃ ρ ∈ Ioo (0:ℝ) 1, ∃ r₀ > 0,
      ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 r₀, ∀ n : ℕ, ∀ x : Ω,
        dist (x:E) y ≤ r/(2*8^n) → (ambientHarmonicFiber κ x).real (closedBall y r)ᶜ ≤ ρ^n := by
  obtain ⟨ρ,hρ,r₀,hr₀,bar⟩ := bounded_rigid_uniform_annular_barrier oΩ bΩ ch
  have hc : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier (bΩ.closure.subset frontier_subset_closure)
  obtain ⟨χ,χs,χc,χ1⟩ := compact_set_ambient_cutoff hc
  refine ⟨ρ,hρ,r₀,hr₀,?_⟩
  intro y hy r hr n x hx
  let φ : ContDiffBump y := ⟨r/2,r,half_pos hr.1,half_lt_self hr.1⟩
  let f (z : E) := χ z*(1-φ z)
  have fs : ContDiff ℝ ∞ f := χs.mul (contDiff_const.sub φ.contDiff)
  have fc : HasCompactSupport f := χc.mul_right
  have fe (z : E) (hz : z ∈ frontier Ω) : f z = 1-φ z := by simp [f,χ1 z hz]
  have f0 (z : E) (hz : z ∈ frontier Ω) : 0 ≤ f z := by rw [fe z hz]; exact sub_nonneg.mpr φ.le_one
  have f1 (z : E) (hz : z ∈ frontier Ω) : f z ≤ 1 := by rw [fe z hz]; linarith [φ.nonneg' z]
  have fl (z : E) (hz : z ∈ frontier Ω) (h : dist z y ≤ r/2) : f z = 0 := by
    rw [fe z hz,φ.one_of_mem_closedBall h,sub_self]
  let u := smoothAmbientGraph fs fc
  obtain ⟨c,hc',_⟩ := euclidean_harmonic_correction hR sub (Nat.succ_pos d) u.val.2
  have cc : AmbientHarmonicCorrection u c := fun b ↦ by simpa only [L2.inner_def] using hc' b
  obtain ⟨v,vh,ve,_⟩ := ambient_harmonic_correction_classical oΩ cc
  have v1 : ∀ z ∈ Ω, v z ≤ 1 :=
    ambient_harmonic_boundary_upper oΩ hR sub (Nat.succ_pos d) fs fc f1 cc vh ve
  have step (s : ℝ) (hs : s ∈ Ioc (0:ℝ) (r/2)) (A : ℝ) (A0 : 0 ≤ A)
      (q : ∀ z ∈ Ω, dist z y ≤ s → v z ≤ A) :
      ∀ z ∈ Ω, dist z y ≤ s/8 → v z ≤ ρ*A := by
    have sr : s < r₀ := by linarith [hs.2,hr.1,hr.2]
    obtain ⟨B,Bs,_,BΔ,B0,B1,Bρ⟩ := bar y hy s ⟨hs.1,sr⟩
    simpa only [zero_add] using
      ambient_harmonic_boundary_annular_step oΩ hR sub fs fc cc vh ve Bs BΔ B0
      (b:=0) (M:=1) hs.1 A0 zero_le_one B1 Bρ
      (fun z hz ↦ by simpa using f1 z hz) (fun z hz ↦ by simpa using v1 z hz)
      (fun z hz h ↦ le_of_eq (fl z hz (h.trans hs.2)))
      (fun z hz h ↦ by simpa using q z hz h)
  have geom := boundary_contraction_geometry (Ω:=Ω) (y:=y) (f:=v)
    (b:=0) (M:=1) (R:=r/2) (τ:=8) (ρ:=ρ)
    (half_pos hr.1) (by norm_num) hρ.1.le
    (fun z hz _ ↦ by simpa using v1 z hz)
    (fun s hs A A0 q z hz h ↦ by
      simpa only [zero_add] using step s hs A A0 (by simpa only [zero_add] using q) z hz h)
    zero_le_one n x x.property (by rw [div_div]; exact hx)
  have upper : v x ≤ ρ^n := by simpa only [zero_add,mul_one] using geom
  let F : C(frontier Ω,ℝ) := ⟨fun z ↦ f z.val,fs.continuous.comp continuous_subtype_val⟩
  have p : (∫ z, F z ∂κ x) = v x := rep x F v
    ⟨f,fs,fc,c,fun _ ↦ rfl,cc,vh,ve⟩
  let J := (Subtype.val : frontier Ω → E) ⁻¹' (closedBall y r)ᶜ
  have Jm : MeasurableSet J := measurable_subtype_coe isClosed_closedBall.measurableSet.compl
  have eq : (ambientHarmonicFiber κ x).real (closedBall y r)ᶜ = (κ x).real J := by
    unfold Measure.real ambientHarmonicFiber
    rw [Measure.map_apply measurable_subtype_coe isClosed_closedBall.measurableSet.compl]
  have iF : Integrable (⇑F) (κ x) := Integrable.of_bound
    F.continuous.measurable.aestronglyMeasurable 1 (ae_of_all _ fun z ↦
      (Real.norm_of_nonneg (f0 z z.property)).trans_le (f1 z z.property))
  have iJ : Integrable (J.indicator (fun _ ↦ (1:ℝ))) (κ x) :=
    (integrable_const _).indicator Jm
  rw [← p] at upper
  rw [eq,← integral_indicator_one Jm]
  refine (integral_mono iJ iF ?_).trans upper
  intro z
  change J.indicator (fun _ ↦ (1:ℝ)) z ≤ f z
  by_cases hz : z ∈ J
  · have zd : r ≤ dist (z:E) y := le_of_lt (lt_of_not_ge (show ¬ dist (z:E) y ≤ r from hz))
    rw [indicator_of_mem hz,fe z z.property,φ.zero_of_le_dist zd,sub_zero]
  · rw [indicator_of_notMem hz]
    exact f0 z z.property

#print axioms canonical_rigid_exterior_geometric_decay
end
end WassersteinHarmonicMapUniqueness
