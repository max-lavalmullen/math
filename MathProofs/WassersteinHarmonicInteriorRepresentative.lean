import MathProofs.WassersteinInteriorRadialMean
import MathProofs.WassersteinRadialApproxIdentity

/-! The scale-independent interior averages give an actual smooth
representative, not merely a list of smooth approximants. -/
open MeasureTheory Set Filter InnerProductSpace ContinuousLinearMap
open scoped ContDiff Topology Convolution InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

def normalizedRadialAverage (u : E → ℝ) (r : ℝ) (c : E) : ℝ :=
  ∫ y, normalizedRadialDensity c r y * u y

theorem normalizedRadialAverage_eq (u : E → ℝ) (r : ℝ) (c : E) :
    normalizedRadialAverage u r c = (radialKernelMass d)⁻¹ * interiorRadialAverage u c r := by
  unfold normalizedRadialAverage normalizedRadialDensity interiorRadialAverage
  simp_rw [mul_assoc,mul_comm (radialKernelScale r _),integral_const_mul]

def normalizedInteriorKernel (r : ℝ) (x : E) : ℝ :=
  (radialKernelMass d)⁻¹ * radialKernelScale r x

theorem normalizedInteriorKernel_smooth (r : ℝ) :
    ContDiff ℝ ∞ (normalizedInteriorKernel (d:=d) r) :=
  contDiff_const.mul (contDiff_const.mul
    (harmonicRadialKernel_smooth.comp (contDiff_id.const_smul _)))

theorem normalizedInteriorKernel_compact {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (normalizedInteriorKernel (d:=d) r) := by
  apply (isCompact_closedBall (0:E) r).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have eq : normalizedInteriorKernel r x = normalizedRadialDensity 0 r x := by
    simp [normalizedInteriorKernel,normalizedRadialDensity]
  apply normalizedRadialDensity_support hr (0:E)
  change normalizedInteriorKernel r x ≠ 0 at hx
  change normalizedRadialDensity 0 r x ≠ 0
  rwa [← eq]

theorem normalizedRadialAverage_eq_convolution (u : E → ℝ) (r : ℝ) :
    normalizedRadialAverage u r = u ⋆[lsmul ℝ ℝ,ℒ] normalizedInteriorKernel r := by
  funext c
  change (∫ y, normalizedRadialDensity c r y * u y) = ∫ y, u y * normalizedInteriorKernel r (c-y)
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  have k : radialKernelScale r (y-c) = radialKernelScale r (c-y) := by
    have N : ‖r⁻¹ • (y-c)‖ = ‖r⁻¹ • (c-y)‖ := by
      calc
        _ = ‖r⁻¹ • (-(c-y))‖ := by rw [neg_sub]
        _ = _ := by rw [smul_neg,norm_neg]
    simp only [radialKernelScale,harmonicRadialKernel,N]
  simp [normalizedRadialDensity,normalizedInteriorKernel,k,mul_comm]

theorem normalizedRadialAverage_smooth {u : E → ℝ} (hu : LocallyIntegrable u ℒ)
    {r : ℝ} (hr : 0 < r) : ContDiff ℝ ∞ (normalizedRadialAverage u r) := by
  rw [normalizedRadialAverage_eq_convolution]
  exact (normalizedInteriorKernel_compact hr).contDiff_convolution_right _ hu
    (normalizedInteriorKernel_smooth r)

theorem interior_weak_harmonic_smooth_representative {Ω : Set E} (ho : IsOpen Ω)
    {u : E → ℝ} {G : E → E} (mu : MemLp u 2 ℒ) (mg : MemLp G 2 ℒ) (Gm : Measurable G)
    (weak : ∀ z : E, weakDirectionalDerivative ℒ Ω z u (directionGrad G z))
    (harm : ∀ η : E → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ω →
      (∫ x, inner ℝ (G x) (gradient η x)) = 0) :
    ∃ v : E → ℝ, ContDiffOn ℝ ∞ v Ω ∧ v =ᵐ[(ℒ).restrict Ω] u ∧
      ∀ c ∈ Ω, ∀ r R : ℝ, 0 < r → r < R → Metric.closedBall c R ⊆ Ω →
        v c = normalizedRadialAverage u r c := by
  classical
  have ex (x : E) (hx : x ∈ Ω) : ∃ R, 0 < R ∧ Metric.closedBall x R ⊆ Ω := by
    obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp ho x hx
    exact ⟨δ/2,by positivity,(Metric.closedBall_subset_ball (by linarith)).trans hsub⟩
  let v (x : E) := if hx : x ∈ Ω then normalizedRadialAverage u ((ex x hx).choose/2) x else 0
  have id (c : E) (hc : c ∈ Ω) (r R : ℝ) (hr : 0 < r) (hR : r < R)
      (hsub : Metric.closedBall c R ⊆ Ω) : v c = normalizedRadialAverage u r c := by
    rw [show v c = normalizedRadialAverage u ((ex c hc).choose/2) c by simp [v,hc]]
    let A := (ex c hc).choose
    have S : Metric.closedBall c (max A R) ⊆ Ω := by
      rcases le_total A R with ab|ba
      · rwa [max_eq_right ab]
      · rw [max_eq_left ba]
        exact (ex c hc).choose_spec.2
    have A0 := (ex c hc).choose_spec.1
    simp only [normalizedRadialAverage_eq]
    congr 1
    exact interiorRadialAverage_constant mu mg Gm weak harm c S
      ⟨by positivity,lt_of_lt_of_le (by dsimp [A]; linarith) (le_max_left _ _)⟩
      ⟨hr,hR.trans_le (le_max_right _ _)⟩
  have hU := mu.locallyIntegrable (by norm_num)
  refine ⟨v,?_,?_,id⟩
  · intro x hx
    obtain ⟨R,hR,hs⟩ := ex x hx
    have r0 : 0 < R/4 := by positivity
    have H : v =ᶠ[𝓝 x] normalizedRadialAverage u (R/4) := by
      filter_upwards [Metric.ball_mem_nhds x r0] with y hy
      have hdist : dist y x < R/4 := hy
      have yok : y ∈ Ω := hs (show dist y x ≤ R by linarith)
      refine id y yok _ (R/2) r0 (by linarith) ?_
      intro z hz
      apply hs
      change dist z x ≤ R
      have D : dist z y ≤ R/2 := hz
      linarith [dist_triangle z y x]
    exact ((normalizedRadialAverage_smooth hU r0).contDiffAt.congr_of_eventuallyEq H).contDiffWithinAt
  · filter_upwards [ae_mono Measure.restrict_le_self (radial_average_ae_tendsto hU),
      ae_restrict_mem ho.measurableSet] with x hh hx
    obtain ⟨R,hR,hs⟩ := ex x hx
    have H : ∀ᶠ r : ℝ in 𝓝[>] 0, normalizedRadialAverage u r x = v x := by
      filter_upwards [Ioo_mem_nhdsGT hR] with r hr
      exact (id x hx r R hr.1 hr.2 hs).symm
    exact (tendsto_nhds_unique (hh.congr' H) tendsto_const_nhds).symm

#print axioms normalizedRadialAverage_smooth
#print axioms interior_weak_harmonic_smooth_representative
end
end WassersteinHarmonicMapUniqueness
