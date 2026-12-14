import MathProofs.WassersteinTangentialTraceZeroLimit
import MathProofs.WassersteinLocalClassicalGradient
import MathProofs.WassersteinRellichEuclideanSplit

open Set Filter Metric MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)
local notation "ℒX" => (volume : Measure X)

set_option maxHeartbeats 1800000 in
theorem flat_tangential_strong_trace_zero
    (i : Fin (d+1)) {U : Set E} (oU : IsOpen U) {u : E → ℝ} (us : ContDiffOn ℝ 1 u U)
    {B O : Set X} (hB : MeasurableSet B) (oO : IsOpen O) (oB : O ⊆ B)
    {T : ℝ} (T0 : 0 < T)
    (strip : B ×ˢ Ioo (0:ℝ) T ⊆ (rellichVerticalSplit i) ⁻¹' U)
    (z : X)
    (m : ∀ t ∈ Ioo (0:ℝ) T, MemLp (fun x => u (rellichVerticalSplit i (x,t))) 2 ((ℒX).restrict B))
    (n : ∀ t ∈ Ioo (0:ℝ) T, MemLp (fun x =>
      inner ℝ (gradient u (rellichVerticalSplit i (x,t))) (rellichVerticalSplit i (z,0))) 2
        ((ℒX).restrict B)) :
    let A := rellichVerticalSplit i
    let F := fun t : ℝ => if h : t ∈ Ioo (0:ℝ) T then (m t h).toLp (fun x => u (A (x,t))) else 0
    let G := fun t : ℝ => if h : t ∈ Ioo (0:ℝ) T then (n t h).toLp
      (fun x => inner ℝ (gradient u (A (x,t))) (A (z,0))) else 0
    ∀ a : Lp ℝ 2 ((ℒX).restrict B), Tendsto F (𝓝[>] (0:ℝ)) (𝓝 0) →
      Tendsto G (𝓝[>] (0:ℝ)) (𝓝 a) → (⇑a) =ᵐ[((ℒX).restrict O)] 0 := by
  classical
  dsimp only
  intro a hF hG
  apply zero_tangential_trace_from_strong_slices hB oO oB _ _ a z hF hG
  intro ψ ps pc pO
  have hT : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0:ℝ) T := Ioo_mem_nhdsGT T0
  filter_upwards [hT] with t ht
  let A := rellichVerticalSplit i
  let P (x : X) := u (A (x,t))
  let Q (x : X) := inner ℝ (gradient u (A (x,t))) (A (z,0))
  rw [dif_pos ht,dif_pos ht]
  have LE : (∫ x, (n t ht).toLp Q x * ψ x ∂((ℒX).restrict B)) = ∫ x, Q x * ψ x ∂ℒX := by
    rw [integral_congr_ae ((n t ht).coeFn_toLp.mono fun x h => congrArg (fun r => r*ψ x) h),
      ← integral_indicator hB]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
    · simp [hx,image_eq_zero_of_notMem_tsupport (fun h => hx (oB (pO h)))]
  have RE : (∫ x, (m t ht).toLp P x * fderiv ℝ ψ x z ∂((ℒX).restrict B)) =
      ∫ x, P x * fderiv ℝ ψ x z ∂ℒX := by
    rw [integral_congr_ae ((m t ht).coeFn_toLp.mono fun x h => congrArg (fun r => r*fderiv ℝ ψ x z) h),
      ← integral_indicator hB]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
    · simp [hx,fderiv_of_notMem_tsupport ℝ (fun h => hx (oB (pO h)))]
  have mo (x : X) (hx : x ∈ O) : A (x,t) ∈ U := strip ⟨oB hx,ht⟩
  have co : ContDiffOn ℝ 1 P O :=
    us.comp (A.contDiff.comp (contDiff_id.prodMk contDiff_const)).contDiffOn mo
  have dP (x : X) (hx : x ∈ O) : fderiv ℝ P x z = Q x := by
    have diff := ((us _ (mo x hx)).contDiffAt (oU.mem_nhds (mo x hx))).differentiableAt le_rfl
    have J := (A.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)))
    have h := congrArg (fun D : X →L[ℝ] ℝ => D z) (diff.hasFDerivAt.comp x J).fderiv
    exact h.trans (gradient_inner_eq_fderiv u (A (x,t)) (A (z,0))).symm
  have H := local_smooth_weakDirectionalDerivative (μ := ℒX) oO co z ψ ps pc pO
  have I : (∫ x, fderiv ℝ P x z * ψ x ∂ℒX) = ∫ x, Q x * ψ x ∂ℒX := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change fderiv ℝ P x z * ψ x = Q x * ψ x
    by_cases hx : x ∈ O
    · rw [dP x hx]
    · simp [image_eq_zero_of_notMem_tsupport (fun h => hx (pO h))]
  rw [I] at H
  change (∫ x, (n t ht).toLp Q x * ψ x ∂((ℒX).restrict B)) =
    -(∫ x, (m t ht).toLp P x * fderiv ℝ ψ x z ∂((ℒX).restrict B))
  rw [LE,RE]
  linarith only [H]

#print axioms flat_tangential_strong_trace_zero
end
end WassersteinHarmonicMapUniqueness
