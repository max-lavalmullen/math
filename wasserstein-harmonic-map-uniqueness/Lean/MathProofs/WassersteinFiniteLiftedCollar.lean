import MathProofs.WassersteinRigidLiftedChords
import MathProofs.WassersteinBadChordCollar
import MathProofs.WassersteinBoundedLipschitzExtension
import Mathlib.Topology.MetricSpace.Thickening

/-! Compactness yields a finite buffered chart cover of all sufficiently
small bad-chord starting collars. Each chart has a fixed lift. -/
open Set Filter MeasureTheory
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1600000
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

theorem chordCollar_eventually_in_frontier_neighborhood {Ω V : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (oV : IsOpen V)
    (cov : frontier Ω ⊆ V) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, chordCollar Ω t ⊆ V := by
  let C := closure Ω ∩ Vᶜ
  have cC : IsCompact C := Metric.isCompact_of_isClosed_isBounded
    (isClosed_closure.inter oV.isClosed_compl) (bΩ.closure.subset inter_subset_left)
  have sC : C ⊆ Ω := by
    intro x hx
    by_contra h
    exact hx.2 (cov (by simpa only [frontier,oΩ.interior_eq,mem_diff] using And.intro hx.1 h))
  obtain ⟨r,r0,rr⟩ := cC.exists_thickening_subset_open oΩ sC
  filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds r0)] with t ht
  intro x hx
  by_contra hv
  have hc : x ∈ C := ⟨subset_closure hx.1,hv⟩
  apply hx.2
  intro w hw
  apply rr
  apply Metric.mem_thickening_iff.mpr
  refine ⟨x,hc,?_⟩
  rw [dist_eq_norm,add_sub_cancel_left]
  exact (by simpa only [Metric.mem_closedBall,dist_zero_right] using hw : ‖w‖ ≤ t).trans_lt ht

theorem finite_buffered_lift_cover {Ω : Set E} (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω)
    (charts : HasRigidLipschitzBoundaryCharts Ω) :
    ∃ (s : Finset (frontier Ω)) (b δ : frontier Ω → ℝ) (e : frontier Ω → E),
      (∀ j, 0 < b j ∧ 0 < δ j) ∧
      (∀ᶠ t : ℝ in 𝓝[>] 0, chordCollar Ω t ⊆
        ⋃ j ∈ (s : Set (frontier Ω)), Metric.ball j.val (b j)) ∧
      ∀ j {t : ℝ}, 0 ≤ t → t ≤ δ j → ∀ {x z : E}, x ∈ Metric.ball j.val (b j) →
        ‖z‖ ≤ 1 → x ∈ Ω → x+t • z ∈ Ω →
        straightInterior Ω x (t • e j) ∧
        straightInterior Ω (x+t • e j) (t • z) ∧
        straightInterior Ω (x+t • z) (t • e j) := by
  classical
  have per (j : frontier Ω) :
      ∃ (e : E) (b δ : ℝ), 0 < b ∧ 0 < δ ∧ ∀ {t : ℝ}, 0 ≤ t → t ≤ δ →
        ∀ {x z : E}, x ∈ Metric.ball j.val b → ‖z‖ ≤ 1 → x ∈ Ω → x+t • z ∈ Ω →
        straightInterior Ω x (t • e) ∧ straightInterior Ω (x+t • e) (t • z) ∧
        straightInterior Ω (x+t • z) (t • e) := by
    have h : j.val ∈ closure Ω \ Ω := by simpa only [frontier,oΩ.interior_eq] using j.property
    obtain ⟨W,i,R,c,g,K,hw,ow,lip,eq⟩ := charts j.val h.1 h.2
    exact local_rigid_chart_has_buffered_lift ow hw i R c lip eq
  choose e b δ b0 d0 good using per
  let V (j : frontier Ω) := Metric.ball j.val (b j)
  have cover : frontier Ω ⊆ ⋃ j : frontier Ω, V j := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (b0 _)⟩
  have cc : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier (bΩ.closure.subset frontier_subset_closure)
  obtain ⟨s,hs⟩ := cc.elim_finite_subcover V (fun _ ↦ Metric.isOpen_ball) cover
  have op : IsOpen (⋃ j ∈ (s : Set (frontier Ω)), V j) :=
    isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  exact ⟨s,b,δ,e,fun j ↦ ⟨b0 j,d0 j⟩,
    chordCollar_eventually_in_frontier_neighborhood oΩ bΩ op hs,good⟩

#print axioms chordCollar_eventually_in_frontier_neighborhood
#print axioms finite_buffered_lift_cover
end
end WassersteinHarmonicMapUniqueness
