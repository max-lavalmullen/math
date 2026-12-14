import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Data.Real.Archimedean

/-! Complete interior segments of an open source set belong to rational
coordinate slabs, whose transverse parameter sets are open. -/
open Set Filter
open scoped Topology
namespace WassersteinHarmonicMapUniqueness

theorem isOpen_continuous_closed_line_slab {X E : Type*} [TopologicalSpace X]
    [TopologicalSpace E] {A : X×ℝ → E} (cA : Continuous A) {Ω : Set E} (oΩ : IsOpen Ω)
    (a b : ℝ) : IsOpen {x : X | ∀ t ∈ Icc a b, A (x,t) ∈ Ω} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  exact (isCompact_Icc (a:=a) (b:=b)).eventually_forall_of_forall_eventually
    (fun t ht ↦ cA.continuousAt (oΩ.mem_nhds (hx t ht)))

theorem open_interval_rational_buffer {U : Set ℝ} (oU : IsOpen U) {a b : ℝ}
    (ab : a ≤ b) (hU : Icc a b ⊆ U) :
    ∃ p q : ℚ, (p:ℝ) < a ∧ b < (q:ℝ) ∧ Icc (p:ℝ) (q:ℝ) ⊆ U := by
  obtain ⟨r,rp,hr⟩ := (isCompact_Icc (a:=a) (b:=b)).exists_thickening_subset_open oU hU
  obtain ⟨p,pa,ap⟩ := exists_rat_btwn (show a-r < a by linarith)
  obtain ⟨q,bq,qb⟩ := exists_rat_btwn (show b < b+r by linarith)
  refine ⟨p,q,ap,bq,fun t ht ↦ hr ?_⟩
  rcases lt_or_ge t a with hta | hat
  · apply Metric.mem_thickening_iff.mpr
    refine ⟨a,⟨le_rfl,ab⟩,?_⟩
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hta)]
    linarith [ht.1]
  rcases le_or_gt t b with htb | hbt
  · exact Metric.self_subset_thickening rp (Icc a b) (show t ∈ Icc a b from ⟨hat,htb⟩)
  · apply Metric.mem_thickening_iff.mpr
    refine ⟨b,⟨ab,le_rfl⟩,?_⟩
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hbt)]
    linarith [ht.2]

theorem continuous_closed_line_segment_rational_slab {X E : Type*} [TopologicalSpace X]
    [TopologicalSpace E] {A : X×ℝ → E} (cA : Continuous A) {Ω : Set E} (oΩ : IsOpen Ω)
    {x : X} {a b : ℝ} (ab : a ≤ b) (inside : ∀ t ∈ Icc a b, A (x,t) ∈ Ω) :
    ∃ p q : ℚ, (p:ℝ) < a ∧ b < (q:ℝ) ∧ ∀ t ∈ Icc (p:ℝ) (q:ℝ), A (x,t) ∈ Ω :=
  open_interval_rational_buffer (oΩ.preimage (cA.comp (continuous_const.prodMk continuous_id))) ab inside

#print axioms isOpen_continuous_closed_line_slab
#print axioms open_interval_rational_buffer
#print axioms continuous_closed_line_segment_rational_slab
end WassersteinHarmonicMapUniqueness
