import MathProofs.PersuasionContractionVolume
import Mathlib.Analysis.Normed.Affine.Isometry

/-! The feasibility margin brackets the Haar volume of a fixed bounded
rational polytope. Constant zero rows are discarded; all other exact
zero sets are Haar-null. This is the analytic target for dyadic volume
enclosures and does not assume a numerical volume oracle. -/
namespace JointPriorBiasPersuasion
open Set MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section

variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype J]

def affineMarginSlice (D : Set E) (f : J → E →ᵃ[ℝ] ℝ) (δ : ℝ) : Set E :=
  {x∈D | ∀ j, δ≤f j x}

theorem affineMarginSlice_measurable {D : Set E} (hD : MeasurableSet D)
    (f : J → E →ᵃ[ℝ] ℝ) (δ : ℝ) : MeasurableSet (affineMarginSlice D f δ) := by
  have h : affineMarginSlice D f δ=D∩(⋂ j, {x | δ≤f j x}) := by
    ext x
    simp [affineMarginSlice]
  rw [h]
  refine hD.inter (MeasurableSet.iInter fun j ↦ ?_)
  exact (isClosed_le continuous_const
    ((AffineMap.continuous_linear_iff).mp (f j).linear.continuous_of_finiteDimensional)).measurableSet

theorem strict_weak_affine_slice_same_measure (μ : Measure E) [μ.IsAddHaarMeasure]
    (D : Set E) (f : J → E →ᵃ[ℝ] ℝ) (hn : ∀ j, ∃ x, f j x≠0) :
    μ {x∈D | ∀ j, 0<f j x}=μ (affineMarginSlice D f 0) := by
  have hz : ∀ᵐ x ∂μ, ∀ j, f j x≠0 := by
    rw [ae_all_iff]
    intro j
    rw [ae_iff]
    have H := null_distinct_affine_tie μ (f j) (0:E →ᵃ[ℝ] ℝ) (by simpa using hn j)
    change μ {x | f j x=0}=0 at H
    simpa only [not_not] using H
  apply measure_congr
  filter_upwards [hz] with x hx
  change (x∈D ∧ ∀ j, 0<f j x)=(x∈D ∧ ∀ j, 0≤f j x)
  apply propext
  exact and_congr_right fun _ ↦ ⟨fun h j ↦ (h j).le,
    fun h j ↦ lt_of_le_of_ne (h j) (Ne.symm (hx j))⟩

theorem affine_volume_brackets_converge (μ : Measure E) [μ.IsAddHaarMeasure]
    (D : Set E) (hD : MeasurableSet D) (hfin : μ D≠∞)
    (f : J → E →ᵃ[ℝ] ℝ) (hn : ∀ j, ∃ x, f j x≠0) (δ : ℕ → ℝ)
    (hδ : Antitone δ) (hδpos : ∀ n, 0<δ n) (hδlim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n ↦ μ.real (affineMarginSlice D f (δ n))) atTop
      (𝓝 (μ.real (affineMarginSlice D f 0))) ∧
    Tendsto (fun n ↦ μ.real (affineMarginSlice D f (-(δ n)))) atTop
      (𝓝 (μ.real (affineMarginSlice D f 0))) := by
  let L := fun n ↦ affineMarginSlice D f (δ n)
  let U := fun n ↦ affineMarginSlice D f (-(δ n))
  let C := affineMarginSlice D f 0
  have hL : Monotone L := by
    intro i j hij x hx
    exact ⟨hx.1,fun k ↦ (hδ hij).trans (hx.2 k)⟩
  have hU : Antitone U := by
    intro i j hij x hx
    exact ⟨hx.1,fun k ↦ (neg_le_neg (hδ hij)).trans (hx.2 k)⟩
  have heL : (⋃ n,L n)={x∈D | ∀ j, 0<f j x} := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨n,hx⟩
      exact ⟨hx.1,fun j ↦ (hδpos n).trans_le (hx.2 j)⟩
    · intro hx
      have H : ∀ᶠ n in atTop, ∀ j, δ n < f j x := by
        apply eventually_all.2
        exact fun j ↦ hδlim.eventually_lt_const (hx.2 j)
      obtain ⟨n,hn⟩ := H.exists
      exact ⟨n,hx.1,fun j ↦ (hn j).le⟩
  have heU : (⋂ n, U n)=C := by
    ext x
    rw [mem_iInter]
    constructor
    · intro hx
      refine ⟨(hx 0).1,fun j ↦ ?_⟩
      by_contra! hz
      obtain ⟨n,hlt⟩ := (hδlim.eventually_lt_const (neg_pos.mpr hz)).exists
      exact (not_lt_of_ge ((hx n).2 j)) (by linarith)
    · intro hx n
      exact ⟨hx.1,fun j ↦ (neg_nonpos.mpr (hδpos n).le).trans (hx.2 j)⟩
  have ht : μ C≠∞ := ne_of_lt ((measure_mono (fun _ hx ↦ hx.1)).trans_lt
      (lt_top_iff_ne_top.mpr hfin))
  have hLow := tendsto_measure_iUnion_atTop (μ:=μ) hL
  rw [heL,strict_weak_affine_slice_same_measure μ D f hn] at hLow
  have hHigh := tendsto_measure_iInter_atTop (μ:=μ)
    (fun n ↦ (affineMarginSlice_measurable hD f (-(δ n))).nullMeasurableSet) hU
    ⟨0,ne_of_lt ((measure_mono (fun _ hx ↦ hx.1 : U 0⊆D)).trans_lt (lt_top_iff_ne_top.mpr hfin))⟩
  rw [heU] at hHigh
  exact ⟨(ENNReal.tendsto_toReal ht).comp hLow,(ENNReal.tendsto_toReal ht).comp hHigh⟩

theorem affine_volume_bracket_gap_eventually_small (μ : Measure E) [μ.IsAddHaarMeasure]
    (D : Set E) (hD : MeasurableSet D) (hfin : μ D≠∞)
    (f : J → E →ᵃ[ℝ] ℝ) (hn : ∀ j, ∃ x, f j x≠0) (δ : ℕ → ℝ)
    (hδ : Antitone δ) (hδpos : ∀ n, 0<δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n in atTop, μ.real (affineMarginSlice D f (-(δ n)))-
      μ.real (affineMarginSlice D f (δ n)) < ε := by
  obtain ⟨hL,hU⟩ := affine_volume_brackets_converge μ D hD hfin f hn δ hδ hδpos hδlim
  have h := hU.sub hL
  rw [sub_self] at h
  exact h.eventually_lt_const hε

#print axioms strict_weak_affine_slice_same_measure
#print axioms affine_volume_brackets_converge
#print axioms affine_volume_bracket_gap_eventually_small

end
end JointPriorBiasPersuasion
