import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Order.Filter.Finite
namespace DecisionDispatch
open Filter Set Metric
open scoped Topology
/-- Uniform upper approximation and pointwise lower approximation of a compact
target imply Hausdorff convergence. This is the finite-net transfer used by
the macroscopic payoff-region result. -/
theorem compact_tail_hausdorff_transfer {X:Type} [PseudoMetricSpace X]
    (A:Set X) (R:ℕ→Set X) (ha:IsCompact A)
    (upper:∀ ε>0,∀ᶠ n:ℕ in atTop,∀ x∈R n,∃ y∈A,dist x y<ε)
    (lower:∀ x∈A,∀ ε>0,∀ᶠ n:ℕ in atTop,∃ y∈R n,dist x y<ε):
    Tendsto (fun n=>hausdorffDist (R n) A) atTop (𝓝 0):=by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨S,sub,fin,cov⟩:=ha.finite_cover_balls (show 0<ε/4 by linarith)
  have H:∀ᶠ n:ℕ in atTop,∀ x∈S,∃ y∈R n,dist x y<ε/4:=
    fin.eventually_all.mpr fun x hx=>lower x (sub hx) (ε/4) (by linarith)
  filter_upwards [upper (ε/2) (by linarith),H] with n U L
  have H1:∀ x∈R n,∃ y∈A,dist x y≤ε/2:=by
    intro x hx
    obtain ⟨y,hy,h⟩:=U x hx
    exact ⟨y,hy,h.le⟩
  have H2:∀ x∈A,∃ y∈R n,dist x y≤ε/2:=by
    intro x hx
    obtain ⟨z,hz⟩:=mem_iUnion.mp (cov hx)
    obtain ⟨zs,hball⟩:=mem_iUnion.mp hz
    obtain ⟨y,hy,h⟩:=L z zs
    refine ⟨y,hy,?_⟩
    have T:dist x z<ε/4:=hball
    exact (dist_triangle x z y).trans (by linarith)
  have D:=hausdorffDist_le_of_mem_dist (show 0≤ε/2 by linarith) H1 H2
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hausdorffDist_nonneg]
  linarith
#print axioms compact_tail_hausdorff_transfer
end DecisionDispatch
