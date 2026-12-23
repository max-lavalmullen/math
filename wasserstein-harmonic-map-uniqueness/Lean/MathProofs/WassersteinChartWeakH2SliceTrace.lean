import MathProofs.WassersteinInwardSliceStrongTrace
import MathProofs.WassersteinLocalClassicalGradient
import MathProofs.WassersteinRellichEuclideanSplit

/-! The actual smooth interior component with a weak L² vertical
derivative has a strong trace on a compact substrip, without an assumed
classical extension to the boundary. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)
local notation "P" => X × ℝ
local notation "ν" => (volume : Measure P)
local notation "ℒ" => (volume : Measure E)
local notation "ℒX" => (volume : Measure X)
local notation "ℒr" => (volume : Measure ℝ)

set_option maxHeartbeats 2050000 in
theorem chart_component_strong_inward_trace (i : Fin (d+1)) {U : Set E} (oU : IsOpen U)
    {f : E → ℝ} (fs : ContDiffOn ℝ 1 f U) (w : Lp ℝ 2 ℒ)
    (hw : weakDirectionalDerivative ℒ U ((rellichVerticalSplit i) (0,1)) f (⇑w))
    {B : Set X} (Bc : IsCompact B) {T : ℝ} (T0 : 0 < T)
    (loc : B ×ˢ Ioo (0:ℝ) T ⊆ (rellichVerticalSplit i) ⁻¹' U) :
    ∃ (m : ∀ t ∈ Ioo (0:ℝ) T, MemLp (fun x => f (rellichVerticalSplit i (x,t))) 2
        ((ℒX).restrict B)) (a : Lp ℝ 2 ((ℒX).restrict B)),
      Tendsto (fun t : ℝ => if h : t ∈ Ioo (0:ℝ) T then (m t h).toLp
        (fun x => f (rellichVerticalSplit i (x,t))) else 0) (𝓝[>] 0) (𝓝 a) := by
  let A := rellichVerticalSplit i
  let ρ := (ℒX).restrict B
  let σ := (ℒr).restrict (Ioo 0 T)
  let F (z : P) := f (A z)
  let V (z : P) := fderiv ℝ f (A z) (A (0,1))
  have Pm := rellichVerticalSplit_preserving i
  have eV := weakDirectionalDerivative_eq_local_classical oU fs EventuallyEq.rfl
    ((Lp.memLp w).locallyIntegrable (by norm_num)) (A (0,1)) hw
  have ep := Pm.quasiMeasurePreserving.ae ((ae_restrict_iff' oU.measurableSet).mp eV)
  have hR : ρ.prod σ = (ν).restrict (B ×ˢ Ioo 0 T) := Measure.prod_restrict _ _
  have e : V =ᵐ[ρ.prod σ] (⇑w ∘ A) := by
    rw [hR]
    filter_upwards [ae_mono Measure.restrict_le_self ep,
      ae_restrict_mem (Bc.isClosed.measurableSet.prod measurableSet_Ioo)] with x hx hs
    exact hx (loc hs)
  have W : MemLp (⇑w ∘ A) 2 (ρ.prod σ) :=
    ((Lp.memLp w).comp_measurePreserving Pm).mono_measure (hR ▸ Measure.restrict_le_self)
  have vI : Integrable (fun z => (V z)^2) (ρ.prod σ) :=
    W.integrable_sq.congr (e.symm.mono fun x hx => congrArg (fun t : ℝ => t^2) hx)
  have m (t : ℝ) (ht : t ∈ Ioo (0:ℝ) T) : MemLp (fun x => F (x,t)) 2 ρ := by
    have hc : ContinuousOn (fun x => F (x,t)) B := fs.continuousOn.comp
      (A.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun x hx => loc (show (x,t) ∈ B ×ˢ Ioo 0 T from ⟨hx,ht⟩))
    haveI : IsFiniteMeasure ρ := ⟨by
      rw [show ρ = (ℒX).restrict B from rfl,Measure.restrict_apply_univ]
      exact Bc.measure_lt_top⟩
    obtain ⟨M,hM⟩ := Bc.exists_bound_of_continuousOn hc
    apply MemLp.of_bound (hc.aestronglyMeasurable_of_isCompact Bc Bc.isClosed.measurableSet) M
    exact (ae_restrict_mem Bc.isClosed.measurableSet).mono (fun x hx => hM x hx)
  have S : ∀ᵐ x ∂ρ, ContDiffOn ℝ 1 (fun t => F (x,t)) (Ioo 0 T) := by
    filter_upwards [ae_restrict_mem Bc.isClosed.measurableSet] with x hx
    exact fs.comp (A.contDiff.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
      (fun t ht => loc (show (x,t) ∈ B ×ˢ Ioo 0 T from ⟨hx,ht⟩))
  have D : ∀ᵐ x ∂ρ, ∀ t ∈ Ioo (0:ℝ) T, deriv (fun a => F (x,a)) t = V (x,t) := by
    filter_upwards [ae_restrict_mem Bc.isClosed.measurableSet] with x hx
    intro t ht
    have u : A (x,t) ∈ U := loc (show (x,t) ∈ B ×ˢ Ioo 0 T from ⟨hx,ht⟩)
    have fd := ((fs _ u).contDiffAt (oU.mem_nhds u)).differentiableAt le_rfl
    have line : HasDerivAt (fun a : ℝ => (x,a)) (0,1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have Al := A.hasFDerivAt.comp_hasDerivAt t line
    exact (fd.hasFDerivAt.comp_hasDerivAt t Al).deriv
  obtain ⟨a,ha⟩ := smooth_inward_slice_strong_trace T0 vI m S D
  exact ⟨m,a,ha⟩

#print axioms chart_component_strong_inward_trace
end
end WassersteinHarmonicMapUniqueness
