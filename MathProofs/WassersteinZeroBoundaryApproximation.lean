import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Group.Basic

open Set Metric Filter
open scoped Topology
namespace MathProofs.WassersteinZeroBoundaryApproximation
variable {X : Type*} [MetricSpace X]

/-- A compact frontier upgrades separate zero Dirichlet limits to a uniform collar bound.
    No continuity away from the frontier (and in particular no bound at a pole) is needed. -/
theorem uniform_open_collar_of_zero_trace {Ω : Set X} {G : X → ℝ}
    (hc : IsCompact (frontier Ω))
    (hG : ∀ y ∈ frontier Ω, Tendsto G (𝓝[Ω] y) (𝓝 0))
    {a : ℝ} (ha : 0 < a) :
    ∃ r > (0 : ℝ), ∃ U : Set X, IsOpen U ∧ cthickening r (frontier Ω) ⊆ U ∧
      ∀ x ∈ U ∩ Ω, ‖G x‖ < a := by
  let W : Set X := {x | x ∈ Ω → ‖G x‖ < a}
  have hsub : frontier Ω ⊆ interior W := by
    intro x hx
    rw [mem_interior_iff_mem_nhds]
    have he : ∀ᶠ y in 𝓝[Ω] x, G y ∈ ball (0:ℝ) a := hG x hx (Metric.ball_mem_nhds (0:ℝ) ha)
    rw [eventually_nhdsWithin_iff] at he
    exact he.mono fun y hy hz => by simpa [Metric.mem_ball,dist_zero_right] using hy hz
  obtain ⟨r,hr,hs⟩ := hc.exists_cthickening_subset_open isOpen_interior hsub
  exact ⟨r,hr,interior W,isOpen_interior,hs,fun x hx => (interior_subset hx.1) hx.2⟩

theorem eventual_frontier_limsup_of_collar_convergence {Ω : Set X} {D : ℕ → Set X}
    {G : X → ℝ} (hc : IsCompact (frontier Ω))
    (hG : ∀ y ∈ frontier Ω, Tendsto G (𝓝[Ω] y) (𝓝 0))
    (hD : ∀ n, D n ⊆ Ω) {e : ℕ → ℝ}
    (eh : Tendsto e atTop (𝓝 0))
    (hfront : ∀ n, ∀ y ∈ frontier (D n), ∃ x ∈ frontier Ω, dist y x ≤ e n)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n in atTop, ∀ y ∈ frontier (D n), ∀ ε > (0:ℝ),
      ∀ᶠ z in 𝓝[D n] y, G z ≤ a+ε := by
  obtain ⟨r,hr,U,oU,hU,small⟩ := uniform_open_collar_of_zero_trace hc hG ha
  filter_upwards [eh.eventually (gt_mem_nhds hr)] with n hn
  intro y hy ε hε
  obtain ⟨x,hx,dy⟩ := hfront n y hy
  have yu : y ∈ U := hU (closedBall_subset_cthickening hx r (dy.trans hn.le))
  have ev := (nhdsWithin_le_nhds (s := D n)) (oU.mem_nhds yu)
  filter_upwards [ev,self_mem_nhdsWithin] with z zo zd
  have zz := small z ⟨zo,hD n zd⟩
  exact ((le_abs_self (G z)).trans (by simpa [Real.norm_eq_abs] using zz.le)).trans
    (le_add_of_nonneg_right hε.le)

theorem continuousAt_indicator_zero_trace {Ω : Set X} {G : X → ℝ}
    (hΩ : IsOpen Ω) {y : X} (hy : y ∈ frontier Ω)
    (hG : Tendsto G (𝓝[Ω] y) (𝓝 0)) :
    ContinuousAt (Ω.indicator G) y := by
  have hy' : y ∉ Ω := by simpa [frontier,hΩ.interior_eq] using hy.2
  rw [ContinuousAt,indicator_of_notMem hy']
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have H := Metric.tendsto_nhds.mp hG ε hε
  rw [eventually_nhdsWithin_iff] at H
  filter_upwards [H] with z hz
  by_cases hzΩ : z ∈ Ω
  · rw [indicator_of_mem hzΩ]
    exact hz hzΩ
  · rw [indicator_of_notMem hzΩ,dist_self]
    exact hε

theorem continuousAt_indicator_of_open_domain {Ω : Set X} {G : X → ℝ} {p : X}
    (hΩ : IsOpen Ω) (hG : ContinuousOn G (Ω \ {p}))
    (htrace : ∀ y ∈ frontier Ω, Tendsto G (𝓝[Ω] y) (𝓝 0))
    {y : X} (hy : y ≠ p) : ContinuousAt (Ω.indicator G) y := by
  by_cases hyt : y ∈ Ω
  · have ht : Ω \ {p} ∈ 𝓝 y := (hΩ.sdiff isClosed_singleton).mem_nhds ⟨hyt,hy⟩
    have hc := (hG y ⟨hyt,hy⟩).continuousAt ht
    have he : ∀ᶠ x in 𝓝 y, x ∈ Ω := hΩ.mem_nhds hyt
    exact hc.congr (he.mono fun z hz => (indicator_of_mem hz G).symm)
  · by_cases hyc : y ∈ closure Ω
    · have hyf : y ∈ frontier Ω := by simpa [frontier,hΩ.interior_eq] using ⟨hyc,hyt⟩
      exact continuousAt_indicator_zero_trace hΩ hyf (htrace y hyf)
    · have hh : ∀ᶠ z in 𝓝 y, z ∉ closure Ω := isClosed_closure.isOpen_compl.mem_nhds hyc
      exact continuousAt_const.congr (hh.mono fun z hz =>
        (indicator_of_notMem (fun hm => hz (subset_closure hm)) G).symm)

#print axioms uniform_open_collar_of_zero_trace
#print axioms eventual_frontier_limsup_of_collar_convergence
#print axioms continuousAt_indicator_of_open_domain
end MathProofs.WassersteinZeroBoundaryApproximation
