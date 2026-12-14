import MathProofs.WassersteinCanonicalPoissonRep
import MathProofs.WassersteinBilipScalarSurfaceTrace
import MathProofs.WassersteinApproachScalarTrace

/-! A prescribed pointwise almost-everywhere approach trace agrees
with the boundary datum of the actual weak harmonic lift. This is
the representation of the existing canonical measure, conditional
only on its surface absolute continuity. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 2200000
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "Z" => (Fin d → ℝ)
local notation "ℒ" => (volume : Measure E)
local notation "A₀" => (zeroDirichletGraph (Set.univ : Set E))

theorem ambient_corrected_graph_correction_unique {Ω : Set E}
    {R : ℝ} (r0 : 0 ≤ R) (sub : Ω ⊆ Metric.closedBall 0 R)
    (u : A₀) {a b : zeroDirichletGraph Ω}
    (ha : AmbientHarmonicCorrection u a) (hb : AmbientHarmonicCorrection u b) : a = b := by
  have A := ha (a-b)
  have B := hb (a-b)
  change inner ℝ (u.val.2+a.val.2) (a.val.2-b.val.2) = 0 at A
  change inner ℝ (u.val.2+b.val.2) (a.val.2-b.val.2) = 0 at B
  rw [inner_add_left] at A B
  have HH : inner ℝ (a.val.2-b.val.2) (a.val.2-b.val.2) = 0 := by
    rw [inner_sub_left]
    linarith only [A,B]
  have norm0 : ‖a.val.2-b.val.2‖ = 0 := by
    rw [real_inner_self_eq_norm_sq] at HH
    exact pow_eq_zero HH
  have E₂ : a.val.2 = b.val.2 := sub_eq_zero.mp (norm_eq_zero.mp norm0)
  have h := zeroDirichletGraph_poincare r0 sub (Nat.succ_pos d) (a-b)
  change ‖a.val.1-b.val.1‖ ≤ (2*R+1)*‖a.val.2-b.val.2‖ at h
  rw [norm0,mul_zero] at h
  exact Subtype.ext (Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))) E₂)

theorem canonical_poisson_uses_actual_bilip_approach_trace {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (neqΩ : Ωᶜ.Nonempty)
    (ch : HasRigidLipschitzBoundaryCharts Ω)
    {R : ℝ} (r0 : 0 ≤ R) (sub : Ω ⊆ Metric.closedBall 0 R)
    {f : E → ℝ} {G : E → E} (mf : MemLp f 2 ℒ) (mg : MemLp G 2 ℒ)
    (weak : ∀ z, weakDirectionalDerivative ℒ Ω z f (directionGrad G z))
    {M : ℝ} (m0 : 0 ≤ M) (bf : ∀ᵐ x ∂(ℒ).restrict Ω, ‖f x‖ ≤ M)
    {u : A₀} {c : zeroDirichletGraph Ω}
    (uf : (⇑u.val.1) =ᵐ[(ℒ).restrict Ω] f) (ug : (⇑u.val.2) =ᵐ[(ℒ).restrict Ω] G)
    (cor : AmbientHarmonicCorrection u c)
    {h : E → ℝ} (hh : HarmonicOnNhd h Ω)
    (he : h =ᵐ[(ℒ).restrict Ω] (⇑(ambientCorrectedLift u c).val.1))
    {κ : Kernel Ω (frontier Ω)} [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (ac : ∀ x, ambientHarmonicFiber κ x ≪ sourceSurface Ω)
    {b₀ : E → ℝ} (mb₀ : Measurable b₀)
    (approach : ∀ p : InwardBoundaryPlaque Ω, HasLipschitzFaceProjection p →
      (∀ x ∈ p.B, ∀ t ∈ Ioc 0 p.T, p.A (x,p.g x-t) ∉ Ω) →
      ∀ᵐ x ∂(volume : Measure Z).restrict p.B, ∃ l : ℝ → ℝ,
        l =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 p.T)] (fun t ↦ f (p.A (x,t+p.g x))) ∧
        Tendsto l (𝓝[Ioc 0 p.T] 0) (𝓝 (b₀ (p.A (x,p.g x))))) :
    ∀ x : Ω, h x = ∫ y, b₀ y ∂ambientHarmonicFiber κ x := by
  obtain ⟨w,a,hs,hc,_,_,k,b,wf,wg,ba,L,_,hk,mb,_,bs,_⟩ :=
    bounded_weak_global_sobolev_trace oΩ bΩ ch mf mg weak m0 bf
  obtain ⟨p,s,_,_,_,pr,out,cv,_⟩ := finite_rigid_bilip_collar_cover oΩ bΩ neqΩ ch
  have BE : b =ᵐ[sourceSurface Ω] b₀ := by
    apply source_surface_ae_of_on_plaques p s cv (measurableSet_eq_fun mb mb₀)
    intro j _
    let Q (x : Z) := (p j).A (x,(p j).g x)
    let ρ := (volume : Measure Z).restrict (p j).B
    letI : IsFiniteMeasure ρ := ⟨by
      change ((volume : Measure Z).restrict (p j).B) univ < ⊤
      rw [Measure.restrict_apply_univ]
      exact (bilip_two_sided_plaque_base_bounded bΩ (p j) (pr j) (out j)).measure_lt_top⟩
    obtain ⟨v,m,_,LpLim,tr,_⟩ :=
      ambient_smooth_sequence_chart_trace_local oΩ w wf bf hs hc ba L
        (p j).preserving (p j).line (p j).mg (p j).mB (p j).Tpos (p j).inside
    have sL : TendstoInMeasure ρ (fun n ↦ a n ∘ Q) atTop (⇑v) := by
      apply TendstoInMeasure.congr_left _ (tendstoInMeasure_of_tendsto_Lp LpLim)
      intro n
      exact (m n).coeFn_toLp
    have pw := surface_ae_on_bilip_plaque (p j) (pr j) (out j) bs
    have L₂ : TendstoInMeasure ρ (fun n ↦ a (k n) ∘ Q) atTop (b ∘ Q) :=
      tendstoInMeasure_of_tendsto_ae
        (fun n ↦ ((hs (k n)).continuous.measurable.comp (p j).lip.continuous.measurable).aestronglyMeasurable) pw
    have first := tendstoInMeasure_ae_unique L₂ (sL.comp hk.tendsto_atTop)
    have second : (⇑v) =ᵐ[ρ] (b₀ ∘ Q) := by
      filter_upwards [tr,approach (p j) (pr j) (out j)] with x ⟨F,cF,vF,eF⟩ ⟨l,el,ll⟩
      exact vF.symm.trans (vertical_inward_limit_eq_trace (p j).Tpos cF (el.trans eF) ll).symm
    exact first.trans second
  let a₀ (n : ℕ) := smoothAmbientGraph (hs n) (hc n)
  have lim : Tendsto a₀ atTop (𝓝 w) := tendsto_subtype_rng.mpr L
  obtain ⟨j,c₀,v,z,hv,hz,_,J⟩ := ambient_harmonic_corrections_classical_limit oΩ r0 sub
    (Nat.succ_pos d) lim
  have wc : AmbientHarmonicCorrection w c :=
    (ambient_harmonic_correction_local oΩ.measurableSet u w c (ug.trans wg.symm)).mp cor
  have C : c₀ = c := ambient_corrected_graph_correction_unique r0 sub w hz.1 wc
  have ze : EqOn h z Ω := ambient_corrected_harmonic_rep_local oΩ u w c (uf.trans wf.symm)
    hh hz.2.1 he (by rw [← C]; exact hz.2.2)
  have fin (x : Ω) : IsFiniteMeasure (ambientHarmonicFiber κ x) := by
    letI := ambientHarmonicFiber_probability κ x
    infer_instance
  have ZL : ∀ x : Ω, z x = ∫ y, b y ∂ambientHarmonicFiber κ x := by
    refine bounded_surface_limit_representation (ambientHarmonicFiber κ) ac fin
      (fun n ↦ (hs n).continuous.measurable) (fun n ↦ Eventually.of_forall (ba n)) hk bs
      (v:=fun n (x : Ω) ↦ v n x) (u:=fun (x : Ω) ↦ z x)
      (fun n ↦ canonical_weak_lift_smooth_rep rep (a n) (hs n) (hc n) (j n) (v n)
        (hv n).1 (hv n).2.1 (hv n).2.2) ?_
    intro x
    exact (J {x.val} (singleton_subset_iff.mpr x.property) isCompact_singleton).tendsto_at (mem_singleton _)
  intro x
  exact (ze x.property).trans ((ZL x).trans (integral_congr_ae ((ac x).ae_le BE)))

#print axioms ambient_corrected_graph_correction_unique
#print axioms canonical_poisson_uses_actual_bilip_approach_trace
end
end WassersteinHarmonicMapUniqueness
