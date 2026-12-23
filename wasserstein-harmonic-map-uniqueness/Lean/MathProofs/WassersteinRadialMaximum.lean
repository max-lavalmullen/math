import MathProofs.WassersteinHarmonicKernelNullSets
import Mathlib.Topology.Order.Compact

open MeasureTheory Set Filter
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 500000
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

/-- Mean-value identity at every small normalized radial average. -/
def HasInteriorRadialMean (Ω : Set E) (u : E → ℝ) : Prop :=
  ∀ (x : E), x ∈ Ω → ∀ r R, 0 < r → r < R → Metric.closedBall x R ⊆ Ω →
    u x = normalizedRadialAverage (d := d) u r x

theorem radialDensity_mul_continuous {Ω : Set E} (oΩ : IsOpen Ω)
    {u : E → ℝ} (uc : ContinuousOn u Ω) (c : E) {r : ℝ} (r0 : 0 < r)
    (cb : Metric.closedBall c r ⊆ Ω) :
    Continuous (fun z ↦ normalizedRadialDensity (d := d) c r z * u z) := by
  let j (z : E) := normalizedRadialDensity (d := d) c r z * u z
  have js : Function.support j ⊆ Metric.closedBall c r := fun z hz ↦
    normalizedRadialDensity_support (d := d) r0 c
      (fun h ↦ hz (mul_eq_zero_of_left h _))
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z ∈ Ω
  · exact ((normalizedRadialDensity_continuous (d := d) c r).continuousOn.mul uc z hz).continuousAt
      (oΩ.mem_nhds hz)
  · have hn : (Metric.closedBall c r)ᶜ ∈ 𝓝 z :=
      Metric.isClosed_closedBall.isOpen_compl.mem_nhds (fun h ↦ hz (cb h))
    exact continuousAt_const.congr (Filter.mem_of_superset hn fun w hw ↦
      show (0:ℝ) = j w from (Function.notMem_support.mp (fun hh ↦ hw (js hh))).symm)

theorem radialDensity_mul_integrable {Ω : Set E} (oΩ : IsOpen Ω)
    {u : E → ℝ} (uc : ContinuousOn u Ω) (c : E) {r : ℝ} (r0 : 0 < r)
    (cb : Metric.closedBall c r ⊆ Ω) :
    Integrable (fun z ↦ normalizedRadialDensity (d := d) c r z * u z) ℒ := by
  let j (z : E) := normalizedRadialDensity (d := d) c r z * u z
  have js : Function.support j ⊆ Metric.closedBall c r := fun z hz ↦
    normalizedRadialDensity_support (d := d) r0 c
      (fun h ↦ hz (mul_eq_zero_of_left h _))
  exact (radialDensity_mul_continuous oΩ uc c r0 cb).integrable_of_hasCompactSupport
      ((isCompact_closedBall c r).of_isClosed_subset (isClosed_tsupport j)
        (closure_minimal js Metric.isClosed_closedBall))

theorem HasInteriorRadialMean.const (Ω : Set E) (a : ℝ) :
    HasInteriorRadialMean Ω (fun _ ↦ a) := by
  intro x _ r R hr _ _
  unfold normalizedRadialAverage
  rw [integral_mul_const, normalizedRadialDensity_mass (d := d) hr x, one_mul]

theorem HasInteriorRadialMean.sub {Ω : Set E} (oΩ : IsOpen Ω) {u v : E → ℝ}
    (uc : ContinuousOn u Ω) (vc : ContinuousOn v Ω)
    (uh : HasInteriorRadialMean Ω u) (vh : HasInteriorRadialMean Ω v) :
    HasInteriorRadialMean Ω (fun x ↦ u x - v x) := by
  intro x hx r R hr hR sub
  have bs := (Metric.closedBall_subset_closedBall hR.le).trans sub
  have U := radialDensity_mul_integrable oΩ uc x hr bs
  have V := radialDensity_mul_integrable oΩ vc x hr bs
  simp only [normalizedRadialAverage, mul_sub]
  rw [integral_sub U V]
  exact congrArg₂ (· - ·) (uh x hx r R hr hR sub) (vh x hx r R hr hR sub)

theorem radial_strong_minimum {Ω : Set E} (oΩ : IsOpen Ω) (pre : IsPreconnected Ω)
    {u : E → ℝ} (uc : ContinuousOn u Ω) (uv : HasInteriorRadialMean Ω u)
    (u0 : ∀ x ∈ Ω, 0 ≤ u x) {x : E} (hx : x ∈ Ω) (xz : u x = 0) :
    ∀ y ∈ Ω, u y = 0 := by
  let Z : Set Ω := {w | u w = 0}
  have cl : IsClosed Z := isClosed_eq (continuousOn_iff_continuous_restrict.mp uc) continuous_const
  have op : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    intro c c0
    obtain ⟨δ,d0,D⟩ := Metric.isOpen_iff.mp oΩ c c.property
    let r := δ/4
    have r0 : 0 < r := by dsimp [r]; positivity
    have R2 : Metric.closedBall (c:E) (2*r) ⊆ Ω :=
      (Metric.closedBall_subset_ball (by dsimp [r]; linarith)).trans D
    have cb : Metric.closedBall (c:E) r ⊆ Ω :=
      (Metric.closedBall_subset_closedBall (by linarith)).trans R2
    let j (z : E) := normalizedRadialDensity (d := d) (c:E) r z * u z
    have js : Function.support j ⊆ Metric.closedBall (c:E) r := fun z hz ↦
      normalizedRadialDensity_support (d := d) r0 c
        (fun h ↦ hz (mul_eq_zero_of_left h _))
    have jc : Continuous j := radialDensity_mul_continuous oΩ uc c r0 cb
    have ji : Integrable j ℒ := radialDensity_mul_integrable oΩ uc c r0 cb
    have J : ∫ z, j z = 0 := (uv c c.property r (2*r) r0 (by linarith) R2).symm.trans c0
    have j0 : 0 ≤ j := by
      intro z
      by_cases hz : z ∈ Ω
      · exact mul_nonneg (normalizedRadialDensity_nonneg (d := d) r0 _ _) (u0 z hz)
      · exact le_of_eq (Function.notMem_support.mp (fun hh ↦ hz (cb (js hh)))).symm
    have az := (integral_eq_zero_iff_of_nonneg j0 ji).mp J
    have ez := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae az) oΩ
      jc.continuousOn continuous_const.continuousOn
    refine Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (c:E) r0)) ?_
    intro w hw
    exact (mul_eq_zero.mp (ez w.property)).resolve_left
      (normalizedRadialDensity_pos_on_ball (d := d) r0 hw).ne'
  letI := isPreconnected_iff_preconnectedSpace.mp pre
  have all : Z = univ := IsClopen.eq_univ ⟨cl,op⟩ ⟨⟨x,hx⟩,xz⟩
  intro y hy
  exact show (⟨y,hy⟩ : Ω) ∈ Z from all ▸ mem_univ _

/-- A continuous radial-mean solution on a bounded source is bounded above
by its boundary values, without any smoothness assumption on the boundary. -/
theorem radial_maximum_on_boundary {Ω : Set E} (oΩ : IsOpen Ω) (pre : IsPreconnected Ω)
    (K : IsCompact (closure Ω)) (bd : (frontier Ω).Nonempty)
    {u : E → ℝ} (uc : ContinuousOn u (closure Ω)) (uv : HasInteriorRadialMean Ω u)
    {m : ℝ} (hm : ∀ z ∈ frontier Ω, u z ≤ m) : ∀ x ∈ closure Ω, u x ≤ m := by
  have K0 : (closure Ω).Nonempty := bd.mono frontier_subset_closure
  obtain ⟨c,hc,H⟩ := K.exists_isMaxOn K0 uc
  have P : ∀ z ∈ closure Ω, u z ≤ u c := fun z hz ↦ H hz
  have U : u c ≤ m := by
    by_cases hc' : c ∈ Ω
    · let w (z : E) := u c - u z
      have wc : ContinuousOn w (closure Ω) := continuousOn_const.sub uc
      have uv' : HasInteriorRadialMean Ω w :=
        (HasInteriorRadialMean.const Ω (u c)).sub oΩ continuousOn_const
          (uc.mono subset_closure) uv
      have zero := radial_strong_minimum oΩ pre (wc.mono subset_closure) uv'
        (fun z hz ↦ sub_nonneg.mpr (P z (subset_closure hz))) hc' (sub_self _)
      obtain ⟨b,hb⟩ := bd
      have bcl : b ∈ closure Ω := frontier_subset_closure hb
      have W : EqOn w (fun _ ↦ (0:ℝ)) (closure Ω) :=
        (show EqOn w (fun _ ↦ (0:ℝ)) Ω from fun z hz ↦ zero z hz).of_subset_closure
          wc continuousOn_const subset_closure Subset.rfl
      exact (sub_eq_zero.mp (W bcl)).le.trans (hm b hb)
    · apply hm c
      rw [frontier,oΩ.interior_eq,mem_diff]
      exact ⟨hc,hc'⟩
  exact fun x hx ↦ (P x hx).trans U

theorem HasInteriorRadialMean.congr {Ω : Set E} {u v : E → ℝ}
    (h : HasInteriorRadialMean Ω u) (eq : EqOn u v Ω) : HasInteriorRadialMean Ω v := by
  intro x hx r R hr hR S
  rw [← eq hx, h x hx r R hr hR S]
  apply integral_congr_ae (ae_of_all _ _)
  intro y
  by_cases hy : y ∈ Ω
  · rw [eq hy]
  · have zero : normalizedRadialDensity (d := d) x r y = 0 := by
      by_contra H
      exact hy (S (Metric.closedBall_subset_closedBall hR.le
        (normalizedRadialDensity_support (d := d) hr x H)))
    simp [zero]

theorem radial_boundary_uniqueness {Ω : Set E} (oΩ : IsOpen Ω) (pre : IsPreconnected Ω)
    (K : IsCompact (closure Ω)) (bd : (frontier Ω).Nonempty) {u v : E → ℝ}
    (uc : ContinuousOn u (closure Ω)) (vc : ContinuousOn v (closure Ω))
    (uh : HasInteriorRadialMean Ω u) (vh : HasInteriorRadialMean Ω v)
    (eq : EqOn u v (frontier Ω)) : EqOn u v (closure Ω) := by
  intro x hx
  have U := radial_maximum_on_boundary oΩ pre K bd (uc.sub vc)
    (uh.sub oΩ (uc.mono subset_closure) (vc.mono subset_closure) vh)
    (fun z hz ↦ sub_nonpos.mpr (eq hz).le) x hx
  have V := radial_maximum_on_boundary oΩ pre K bd (vc.sub uc)
    (vh.sub oΩ (vc.mono subset_closure) (uc.mono subset_closure) uh)
    (fun z hz ↦ sub_nonpos.mpr (eq hz).ge) x hx
  exact le_antisymm (sub_nonpos.mp U) (sub_nonpos.mp V)

#print axioms HasInteriorRadialMean.congr
#print axioms radial_boundary_uniqueness
#print axioms radialDensity_mul_continuous
#print axioms radialDensity_mul_integrable
#print axioms HasInteriorRadialMean.sub
#print axioms radial_strong_minimum
#print axioms radial_maximum_on_boundary
end
end WassersteinHarmonicMapUniqueness
