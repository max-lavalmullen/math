import Mathlib.Topology.Order.Lattice
import MathProofs.WassersteinConfinedMetricTraceLift
import MathProofs.WassersteinBilipTransportBoundary
import MathProofs.WassersteinVerticalDirichletTrace
import MathProofs.WassersteinBoundedEVIShift
import MathProofs.WassersteinApproachScalarTrace

/-! Transport the original metric trace and zero Poisson-time trace
along the same inward fibers. Exceptional slices are replaced by
actual limiting representatives in the correct measure class. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1700000
variable {d q : ℕ} {K : Set (Coord q)} {Ω : Set (SourceEuclidean (d+1))}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "Z" => (Fin d → ℝ)
local notation "P" => ProbabilityMeasure K
local notation "T" => phaseCoordinatesToEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)

theorem plaque_phase_ae_from_ambient (p : InwardBoundaryPlaque Ω) {Q : E → Prop}
    (hq : ∀ᵐ x ∂ℒ, Q x) :
    ∀ᵐ x ∂(volume : Measure Z).restrict p.B,
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 p.T), Q (p.A (x,t+p.g x)) := by
  let H (z : Z×ℝ) := p.A (z.1,z.2+p.g z.1)
  have hH : MeasurePreserving H ((volume : Measure Z).prod (volume : Measure ℝ)) ℒ :=
    p.preserving.comp (graphShear_measurePreserving volume p.mg)
  have H' : ∀ᵐ z ∂((volume : Measure Z).prod (volume : Measure ℝ)).restrict (p.B ×ˢ Ioc 0 p.T), Q (H z) :=
    ae_mono Measure.restrict_le_self (hH.quasiMeasurePreserving.ae hq)
  rw [← Measure.prod_restrict] at H'
  exact ae_ae_of_ae_prod H'

theorem confined_poisson_shift_approach (oΩ : IsOpen Ω) (p : InwardBoundaryPlaque Ω)
    (out : ∀ x ∈ p.B, ∀ t ∈ Ioc 0 p.T, p.A (x,p.g x-t) ∉ Ω)
    (hK : IsCompact K) (neK : K.Nonempty)
    {κ : Kernel X Y} {a g : E → P}
    (law : ∀ x ∈ Ω, κ ((T).symm x) = confinedLaw (a x))
    (tr : PhaseChartTransportTrace volume p.B p.T p.A p.g κ
      (fun x ↦ confinedLaw (g (p.A (x,p.g x)))))
    (ξ : zeroDirichletGraph Ω) {φ : E → ℝ}
    (eφ : φ =ᵐ[ℒ] (⇑ξ.val.1)) (nφ : ∀ x, 0 ≤ φ x)
    {S : ℝ → P → P} {Ent : P → ℝ}
    (cs : ∀ z, Continuous (fun t ↦ S t z))
    (evi : IntegratedEVI (fun x y ↦ confinedProbabilityDist x y ^ 2) Ent S)
    (hE : LowerSemicontinuous Ent)
    (dec : ∀ x, AntitoneOn (fun t ↦ Ent (S t x)) (Ici 0))
    (ct : ∀ r ≥ (0:ℝ), ∀ x y, confinedProbabilityDist (S r x) (S r y) ≤ confinedProbabilityDist x y)
    (sg : ∀ r s, 0 ≤ r → 0 ≤ s → ∀ x, S (r+s) x = S r (S s x))
    {M : ℝ} (m0 : 0 ≤ M) (osc : ∀ x y, Ent x-Ent y ≤ M)
    {δ : ℝ} (δ0 : 0 ≤ δ) :
    ∀ᵐ x ∂(volume : Measure Z).restrict p.B, ∃ w : ℝ → P,
      w =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 p.T)]
        (fun t ↦ S (δ+φ (p.A (x,t+p.g x))) (a (p.A (x,t+p.g x)))) ∧
      Tendsto w (𝓝[Ioc 0 p.T] 0) (𝓝 (S δ (g (p.A (x,p.g x))))) ∧
      (0 < δ → Tendsto (fun t ↦ Ent (w t)) (𝓝[Ioc 0 p.T] 0)
        (𝓝 (Ent (S δ (g (p.A (x,p.g x))))))) := by
  have boundary (x : Z) (hx : x ∈ p.B) : p.A (x,p.g x) ∉ Ω := by
    have J : p.A (x,p.g x) ∈ closure Ω \ interior Ω :=
      two_sided_boundary_plaque_patch_subset_frontier p out ⟨x,hx,rfl⟩
    exact fun ha ↦ J.2 (by rwa [oΩ.interior_eq])
  obtain ⟨_,tz⟩ := dirichlet_graph_chart_zero_trace ξ p.preserving p.line p.mg p.mB
    boundary p.Tpos.le
  have A := plaque_phase_ae_from_ambient p eφ
  filter_upwards [tr,tz,A,ae_restrict_mem p.mB] with x ⟨F,_,eF,lF⟩ hZ eZ hx
  let r (t : ℝ) := p.A (x,t+p.g x)
  let g₀ := g (p.A (x,p.g x))
  have eA : F =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 p.T)] (fun t ↦ confinedLaw (a (r t))) := by
    filter_upwards [eF,ae_restrict_mem measurableSet_Ioc] with t eq htm
    exact eq.trans (law (r t) (p.inside x hx t htm))
  obtain ⟨u,eu,lu⟩ := confined_trace_lift_ae hK neK eA lF
  dsimp only at hZ
  let L (s : ℝ) := ∫ t in 0..s, inner ℝ (ξ.val.2 (p.A (x,t+p.g x))) p.e
  let θ (t : ℝ) := max 0 (L t)
  have incl : Ioc (0:ℝ) p.T ⊆ Ici 0 := fun _ h ↦ h.1.le
  have et : θ =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 p.T)] (fun t ↦ φ (r t)) := by
    filter_upwards [ae_mono (Measure.restrict_mono_set _ incl) hZ.2.2,eZ] with t h e
    have H : φ (r t) = L t := e.trans h
    change max 0 (L t) = φ (r t)
    rw [← H,max_eq_right (nφ _)]
  have cθ : ContinuousOn θ (Ici 0) := continuousOn_const.sup hZ.1
  have lθ : Tendsto θ (𝓝[Ioc 0 p.T] 0) (𝓝 0) := by
    have h := ((cθ 0 left_mem_Ici).mono incl).tendsto
    simpa only [θ,show L 0 = 0 from hZ.2.1,max_self] using h
  letI : MetricSpace P := confinedWassersteinMetric hK neK
  let v (t : ℝ) := S (δ+θ t) (u t)
  have nn : ∀ᶠ t : ℝ in 𝓝[Ioc 0 p.T] 0, 0 ≤ θ t :=
    Eventually.of_forall (fun _ ↦ le_max_left _ _)
  refine ⟨v,?_,inward_shift_flow_trace lu lθ nn δ0 (cs g₀).continuousAt.continuousWithinAt ct,?_⟩
  · filter_upwards [et,eu] with t ht hu
    change S (δ+θ t) (u t) = S (δ+φ (r t)) (a (r t))
    rw [ht,hu]
  · intro dp
    exact (bounded_evi_shifted_trace evi hE dec ct sg m0 osc dp lu lθ nn).2

theorem confined_approach_gives_transport_trace (p : InwardBoundaryPlaque Ω)
    (hK : IsCompact K) (neK : K.Nonempty)
    {η : Kernel X Y} {u : E → P} {g : Z → P}
    (law : ∀ x ∈ Ω, η ((T).symm x) = confinedLaw (u x))
    (approach : ∀ᵐ x ∂(volume : Measure Z).restrict p.B, ∃ v : ℝ → P,
      v =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 p.T)] (fun t ↦ u (p.A (x,t+p.g x))) ∧
      Tendsto v (𝓝[Ioc 0 p.T] 0) (𝓝 (g x))) :
    PhaseChartTransportTrace volume p.B p.T p.A p.g η (fun x ↦ confinedLaw (g x)) := by
  letI : MetricSpace P := confinedWassersteinMetric hK neK
  filter_upwards [approach,ae_restrict_mem p.mB] with x ⟨v,ev,lv⟩ hx
  refine ⟨fun t ↦ confinedLaw (v t),fun t ↦ confinedLaw_isProbability (v t),?_,?_⟩
  · filter_upwards [ev,ae_restrict_mem measurableSet_Ioc] with t e ht
    exact (congrArg confinedLaw e).trans (law _ (p.inside x hx t ht)).symm
  · simp_rw [confined_wassersteinSquared_eq_ofReal hK]
    have H := (tendsto_iff_dist_tendsto_zero.mp lv).pow 2
    have J := (ENNReal.continuous_ofReal.tendsto ((0:ℝ)^2)).comp H
    simpa only [Function.comp_def,zero_pow (by decide : (2:ℕ) ≠ 0),ENNReal.ofReal_zero] using J

theorem confined_entropy_approach_identifies_strip_trace (p : InwardBoundaryPlaque Ω)
    {u : E → P} {g : Z → P} {f : E → ℝ} {Ent : P → ℝ}
    (ef : ∀ x ∈ Ω, f x = Ent (u x))
    {b : Lp ℝ 2 ((volume : Measure Z).restrict p.B)}
    (tr : ChartStripTrace p.T (fun z ↦ f (p.A (z.1,z.2+p.g z.1))) b)
    (approach : ∀ᵐ x ∂(volume : Measure Z).restrict p.B, ∃ v : ℝ → P,
      v =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 p.T)] (fun t ↦ u (p.A (x,t+p.g x))) ∧
      Tendsto (fun t ↦ Ent (v t)) (𝓝[Ioc 0 p.T] 0) (𝓝 (Ent (g x)))) :
    (⇑b) =ᵐ[(volume : Measure Z).restrict p.B] (fun x ↦ Ent (g x)) := by
  filter_upwards [tr,approach,ae_restrict_mem p.mB] with x ⟨F,cF,bF,eF⟩ ⟨v,ev,lv⟩ hx
  have evF : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 p.T), Ent (v t) = F t := by
    filter_upwards [ev,eF,ae_restrict_mem measurableSet_Ioc] with t e e' ht
    change f (p.A (x,t+p.g x)) = F t at e'
    rw [e,← ef _ (p.inside x hx t ht),e']
  exact bF.symm.trans (vertical_inward_limit_eq_trace p.Tpos cF evF lv).symm

#print axioms plaque_phase_ae_from_ambient
#print axioms confined_poisson_shift_approach
#print axioms confined_approach_gives_transport_trace
#print axioms confined_entropy_approach_identifies_strip_trace
end
end WassersteinHarmonicMapUniqueness
