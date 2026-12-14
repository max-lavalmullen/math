import MathProofs.WassersteinEntropyBoundaryFinal
import MathProofs.WassersteinGaussianLabelSourceLimit

/-! A full-measure set of good inward points yields a sequence, and the
strong trace argument identifies the value of the constant on the entire
source, not merely on the selected points. -/
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem inward_good_sequence {δ : ℝ} (hδ : 0 < δ) {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo 0 δ), P t) :
    ∃ t : ℕ → ℝ, (∀ n, t n ∈ Ioo 0 δ ∧ P (t n)) ∧ Tendsto t atTop (𝓝[>] (0:ℝ)) := by
  have ex (n : ℕ) : ∃ t ∈ Ioo (0:ℝ) (min δ (1/((n:ℝ)+1))), P t := by
    let r : ℝ := min δ (1/((n:ℝ)+1))
    have r0 : 0 < r := lt_min hδ (by positivity)
    apply Measure.exists_mem_of_measure_ne_zero_of_ae
      (isOpen_Ioo.measure_ne_zero volume (nonempty_Ioo.mpr r0))
    exact ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl (min_le_left _ _)) le_rfl) hP
  choose t ht hp using ex
  have hh (n : ℕ) : t n ∈ Ioo (0:ℝ) δ ∧ P (t n) :=
    ⟨⟨(ht n).1,(ht n).2.trans_le (min_le_left _ _)⟩,hp n⟩
  have T : Tendsto (fun n : ℕ ↦ (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=(1:ℝ))))
  have t0 : Tendsto t atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds T
      (fun n ↦ (ht n).1.le) (fun n ↦ (ht n).2.le.trans (min_le_right _ _))
  exact ⟨t,hh,tendsto_nhdsWithin_iff.2 ⟨t0,Eventually.of_forall fun n ↦ (ht n).1⟩⟩

theorem eq_ae_after_identifying_label_constant {d q : ℕ}
    (μ ν : Kernel (Coord d) (Coord q)) [IsMarkovKernel μ] [IsMarkovKernel ν]
    {Ω : Set (Coord d)}
    (C : ∀ᵐ x ∂volume.restrict Ω, rawSourceLabelStatistic μ ν x = 1/4) :
    ∀ᵐ x ∂volume.restrict Ω, μ x = ν x := by
  filter_upwards [C] with x hx
  apply eq_of_mixtureLabel_centered_zero
  rw [mixtureLabel_centered_eq_second]
  change rawSourceLabelStatistic μ ν x-1/4 = 0
  rw [hx,sub_self]

/-- Once one good boundary sequence is constructed, the paper's compact
power-entropy argument forces equality on the whole connected source where
the second moment is a.e. constant. The sequence is required to lie in the
actual full-measure constancy set, not just at arbitrary interior points. -/
theorem same_laws_ae_of_boundary_sequence {d q : ℕ} {β : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (μ ν : Kernel (Coord d) (Coord q)) [IsMarkovKernel μ] [IsMarkovKernel ν]
    {Ω : Set (Coord d)} {c : ℝ}
    (C : ∀ᵐ x ∂volume.restrict Ω, rawSourceLabelStatistic μ ν x = c)
    (z : ℕ → Coord d) (cz : ∀ n, rawSourceLabelStatistic μ ν (z n) = c)
    (bdry : ProbabilityMeasure (Coord q)) (a b : ℕ → ProbabilityMeasure (Coord q))
    (aa : ∀ n, (a n : Measure (Coord q)) = μ (z n))
    (bb : ∀ n, (b n : Measure (Coord q)) = ν (z n))
    {S : Set (Coord q)} (hS : IsCompact S) (bdryS : (bdry : Measure (Coord q)) Sᶜ = 0)
    (aS : ∀ n, (a n : Measure (Coord q)) Sᶜ = 0)
    (bS : ∀ n, (b n : Measure (Coord q)) Sᶜ = 0)
    (ac : (bdry : Measure (Coord q)) ≪ volume) (ha : Tendsto a atTop (𝓝 bdry)) (hb : Tendsto b atTop (𝓝 bdry))
    (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 (powerEntropy β (bdry : Measure (Coord q)))))
    (ua : ∀ᶠ n in atTop, powerEntropy β (a n : Measure (Coord q)) ≤ u n)
    (ub : ∀ᶠ n in atTop, powerEntropy β (b n : Measure (Coord q)) ≤ u n) :
    ∀ᵐ x ∂volume.restrict Ω, μ x = ν x := by
  obtain ⟨ce,_⟩ := entropy_comparison_boundary_final_step hβ hβ' bdry a b hS bdryS aS bS ac ha hb u hu ua ub c
    (fun n ↦ by rw [aa,bb]; exact cz n)
  exact eq_ae_after_identifying_label_constant μ ν (C.mono fun x hx ↦ hx.trans ce)

#print axioms same_laws_ae_of_boundary_sequence
#print axioms inward_good_sequence
#print axioms eq_ae_after_identifying_label_constant
end
end WassersteinHarmonicMapUniqueness
