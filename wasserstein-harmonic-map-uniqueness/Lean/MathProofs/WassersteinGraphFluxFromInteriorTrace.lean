import MathProofs.WassersteinLocalRellichDivergence
import MathProofs.WassersteinTruncatedFlatFlux

/-! Green/Rellich divergence on a graph epigraph from an inward
boundary moment, without extending the differentiated field through
the boundary. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure InnerProductSpace ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "P" => X × ℝ
local notation "E" => SourceEuclidean (d+1)
local notation "ν" => (volume : Measure P)
local notation "ℒ" => (volume : Measure E)

theorem flatChart_preimage_epigraph (i : Fin (d+1)) {g : X → ℝ} (gc : Continuous g) :
    (flatChart i g gc) ⁻¹' (rellichSmoothEpigraph i g) = {z : P | 0 < z.2} := by
  ext z
  let A := rellichVerticalSplit i
  change (g (A.symm (A (z.1,z.2+g z.1))).1 < (A.symm (A (z.1,z.2+g z.1))).2) ↔ 0 < z.2
  rw [A.symm_apply_apply]
  simp

theorem flatPhysicalFlux_contDiffOn_pos (i : Fin (d+1)) {g : X → ℝ} (gs : ContDiff ℝ 2 g)
    {F : E → E} (Fs : ContDiffOn ℝ 1 F (rellichSmoothEpigraph i g)) :
    ContDiffOn ℝ 1 (flatPhysicalFlux i g F) {z : P | 0 < z.2} := by
  let A := rellichVerticalSplit i
  let T := flatChart i g gs.continuous
  let H := A.symm ∘ F ∘ T
  have Ts : ContDiff ℝ 1 (T : P → E) :=
    A.contDiff.comp (contDiff_fst.prodMk (contDiff_snd.add
      ((gs.of_le (by norm_num)).comp contDiff_fst)))
  have M : MapsTo T {z : P | 0 < z.2} (rellichSmoothEpigraph i g) :=
    fun x hx => by
      change x ∈ T ⁻¹' rellichSmoothEpigraph i g
      rw [show T ⁻¹' rellichSmoothEpigraph i g = _ from flatChart_preimage_epigraph i gs.continuous]
      exact hx
  have hs : ContDiffOn ℝ 1 H {z : P | 0 < z.2} :=
    A.symm.contDiff.comp_contDiffOn (Fs.comp Ts.contDiffOn M)
  have ds : ContDiff ℝ 1 (fun z : P => fderiv ℝ g z.1) :=
    (gs.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).comp contDiff_fst
  exact hs.fst.prodMk (hs.snd.sub (ds.contDiffOn.clm_apply hs.fst))

theorem flatPhysicalFlux_compact (i : Fin (d+1)) {g : X → ℝ} (gc : Continuous g)
    {F : E → E} (Fc : HasCompactSupport F) :
    HasCompactSupport (flatPhysicalFlux i g F) := by
  let A := rellichVerticalSplit i
  have c : HasCompactSupport (A.symm ∘ F ∘ A) :=
    (Fc.comp_homeomorph A.toHomeomorph).comp_left (g := A.symm) (map_zero _)
  exact graphShearFlux_compact gc c

set_option maxHeartbeats 1700000 in
theorem epigraph_divergence_from_inward_trace (i : Fin (d+1)) {g : X → ℝ} (gs : ContDiff ℝ 2 g)
    {F : E → E} (Fs : ContDiffOn ℝ 1 F (rellichSmoothEpigraph i g))
    (Fc : HasCompactSupport F)
    (Fi : IntegrableOn (sourceTraceDivergence F) (rellichSmoothEpigraph i g) ℒ)
    {a : ℝ} (trace : Tendsto (fun t : ℝ => ∫ x : X, (flatPhysicalFlux i g F (x,t)).2)
      (𝓝[>] (0:ℝ)) (𝓝 a)) :
    ∫ z in rellichSmoothEpigraph i g, sourceTraceDivergence F z ∂ℒ = -a := by
  let T := flatChart i g gs.continuous
  let U := rellichSmoothEpigraph i g
  let D : Set P := {z | 0 < z.2}
  let K := flatPhysicalFlux i g F
  have oU : IsOpen U := (isOpen_lt (gs.continuous.comp continuous_fst) continuous_snd).preimage
    (rellichVerticalSplit i).symm.continuous
  have pre : T ⁻¹' U = D := flatChart_preimage_epigraph i gs.continuous
  have mt := flatChart_preserving i g gs.continuous
  have em := T.toMeasurableEquiv.measurableEmbedding
  have eq : (fun z => sourceTraceDivergence F (T z)) =ᵐ[(ν).restrict D] productFluxDivergence K := by
    filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const measurable_snd :
      MeasurableSet D)] with z hz
    have hu : T z ∈ U := by change z ∈ T ⁻¹' U; rwa [pre]
    have fd := ((Fs _ hu).contDiffAt (oU.mem_nhds hu)).differentiableAt le_rfl
    exact (flatPhysicalFlux_divergence_at i gs z fd).symm
  have hI := (mt.integrableOn_comp_preimage em).mpr Fi
  rw [pre] at hI
  have Ki : IntegrableOn (productFluxDivergence K) D ν := hI.congr eq
  have H := mt.setIntegral_preimage_emb em (sourceTraceDivergence F) U
  rw [pre] at H
  rw [← H,integral_congr_ae eq]
  exact flat_flux_one_sided_boundary_limit (flatPhysicalFlux_contDiffOn_pos i gs Fs)
    (flatPhysicalFlux_compact i gs.continuous Fc) Ki trace

#print axioms epigraph_divergence_from_inward_trace
end
end WassersteinHarmonicMapUniqueness
