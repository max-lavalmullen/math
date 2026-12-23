import MathProofs.WassersteinCanonicalHarmonicLift
import Mathlib.Topology.MetricSpace.Thickening

/-! Quantitative, compact-uniform stability of the canonical harmonic lift. -/
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "U" => (Lp ℝ 2 ℒ)

def interiorKernelLp {r : ℝ} (hr : 0 < r) : U :=
  ((normalizedInteriorKernel_smooth (d:=d) r).continuous.memLp_of_hasCompactSupport
    (μ := ℒ) (p := 2) (normalizedInteriorKernel_compact hr)).toLp (normalizedInteriorKernel r)

theorem normalizedRadialAverage_eq_lp_inner {r : ℝ} (hr : 0 < r) (c : E) (u : U) :
    normalizedRadialAverage (⇑u) r c =
      inner ℝ (Lp.compMeasurePreserving _
        (measurePreserving_add_right ℒ (-c)) (interiorKernelLp hr)) u := by
  let p := measurePreserving_add_right ℒ (-c)
  let K := interiorKernelLp (d:=d) hr
  have h₁ := Lp.coeFn_compMeasurePreserving K p
  have h₂ : (⇑K) =ᵐ[ℒ] normalizedInteriorKernel r := MemLp.coeFn_toLp _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h₁, p.quasiMeasurePreserving.ae h₂] with x hx hy
  change Lp.compMeasurePreserving _ p K x = K (x + -c) at hx
  change K (x + -c) = normalizedInteriorKernel r (x + -c) at hy
  change normalizedRadialDensity c r x * u x = inner ℝ (Lp.compMeasurePreserving _ p K x) (u x)
  rw [hx,hy]
  change normalizedRadialDensity c r x * u x = u x * normalizedInteriorKernel r (x + -c)
  simp [normalizedRadialDensity, normalizedInteriorKernel, sub_eq_add_neg, mul_comm]

theorem normalizedRadialAverage_sub_le {r : ℝ} (hr : 0 < r) (c : E) (u v : U) :
    |normalizedRadialAverage (⇑u) r c - normalizedRadialAverage (⇑v) r c| ≤
      ‖interiorKernelLp (d:=d) hr‖ * ‖u-v‖ := by
  rw [normalizedRadialAverage_eq_lp_inner hr, normalizedRadialAverage_eq_lp_inner hr,
    ← inner_sub_right, ← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans_eq (congrArg (· * ‖u-v‖)
    (Lp.norm_compMeasurePreserving _ _))

def HasInteriorRadialFormula (Ω : Set E) (u : U) (v : E → ℝ) : Prop :=
  ∀ c ∈ Ω, ∀ r R : ℝ, 0 < r → r < R → Metric.closedBall c R ⊆ Ω →
    v c = normalizedRadialAverage (⇑u) r c

theorem harmonic_rep_compact_lipschitz {Ω K : Set E} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (sub : K ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u w : U) (v z : E → ℝ),
      HasInteriorRadialFormula Ω u v → HasInteriorRadialFormula Ω w z →
      ∀ c ∈ K, |v c - z c| ≤ C * ‖u-w‖ := by
  obtain ⟨R,hR,hsub⟩ := hK.exists_cthickening_subset_open hΩ sub
  have hr : 0 < R/2 := by positivity
  refine ⟨‖interiorKernelLp (d:=d) hr‖,norm_nonneg _,?_⟩
  intro u w v z hv hz c hc
  have hc' : Metric.closedBall c R ⊆ Ω := (Metric.closedBall_subset_cthickening hc R).trans hsub
  rw [hv c (sub hc) _ _ hr (by linarith) hc', hz c (sub hc) _ _ hr (by linarith) hc']
  exact normalizedRadialAverage_sub_le hr c u w

theorem harmonic_rep_compact_uniform_tendsto {Ω K : Set E} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (sub : K ⊆ Ω) {I : Type*} {l : Filter I}
    {u : I → U} {w : U} (lim : Tendsto u l (𝓝 w))
    {v : I → E → ℝ} {z : E → ℝ} (hv : ∀ i, HasInteriorRadialFormula Ω (u i) (v i))
    (hz : HasInteriorRadialFormula Ω w z) : TendstoUniformlyOn v z l K := by
  obtain ⟨C,_,B⟩ := harmonic_rep_compact_lipschitz hΩ hK sub
  have L : Tendsto (fun i ↦ C * dist (u i) w) l (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul
      (tendsto_iff_dist_tendsto_zero.mp lim)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hε' : Iio ε ∈ 𝓝 (0:ℝ) := Iio_mem_nhds hε
  filter_upwards [L.eventually hε'] with i hi x hx
  rw [dist_comm (z x), Real.dist_eq]
  exact (B (u i) w (v i) z (hv i) hz x hx).trans_lt (by simpa only [dist_eq_norm] using hi)

theorem harmonic_rep_unique {Ω : Set E} (hΩ : IsOpen Ω) {v z : E → ℝ}
    (hv : HarmonicOnNhd v Ω) (hz : HarmonicOnNhd z Ω)
    (a : v =ᵐ[(ℒ).restrict Ω] z) : EqOn v z Ω := by
  exact MeasureTheory.Measure.eqOn_open_of_ae_eq a hΩ
    (fun x hx ↦ (hv x hx).1.continuousAt.continuousWithinAt)
    (fun x hx ↦ (hz x hx).1.continuousAt.continuousWithinAt)

theorem harmonic_rep_pointwise_range {Ω : Set E} (hΩ : IsOpen Ω)
    {u v : E → ℝ} (hv : HarmonicOnNhd v Ω) (a : v =ᵐ[(ℒ).restrict Ω] u)
    {L H : ℝ} (R : L ≤ H) (r : ∀ᵐ x ∂(ℒ).restrict Ω, L ≤ u x ∧ u x ≤ H) :
    ∀ x ∈ Ω, L ≤ v x ∧ v x ≤ H := by
  let q : E → ℝ := fun x ↦ max L (min H (v x))
  have cv : ContinuousOn v Ω := fun x hx ↦ (hv x hx).1.continuousAt.continuousWithinAt
  have cq : ContinuousOn q Ω := continuous_max.comp_continuousOn (continuousOn_const.prodMk (continuous_min.comp_continuousOn (continuousOn_const.prodMk cv)))
  have ae : v =ᵐ[(ℒ).restrict Ω] q := by
    filter_upwards [a,r] with x ax rx
    simp [q,ax,max_eq_right rx.1,min_eq_right rx.2]
  have eq := MeasureTheory.Measure.eqOn_open_of_ae_eq ae hΩ cv cq
  intro x hx
  rw [eq hx]
  exact ⟨le_max_left _ _,max_le R (min_le_left _ _)⟩

#print axioms harmonic_rep_unique
#print axioms harmonic_rep_pointwise_range
#print axioms normalizedRadialAverage_eq_lp_inner
#print axioms normalizedRadialAverage_sub_le
#print axioms harmonic_rep_compact_lipschitz
#print axioms harmonic_rep_compact_uniform_tendsto
end
end WassersteinHarmonicMapUniqueness
