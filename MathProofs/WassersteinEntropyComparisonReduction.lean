import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith

/-! The two limiting steps in the bounded entropy comparison, separating
the exact scalar argument from the Sobolev and flow-existence inputs. -/
open Filter Set
open scoped Topology
namespace WassersteinHarmonicMapUniqueness

theorem weak_evi_pass_lower_limit {ι : Type*} {F : Filter ι} [F.NeBot]
    {a b : ι → ℝ} {A B C η : ℝ} (lsc : ∀ r < A, ∀ᶠ i in F, r ≤ a i)
    (lim : Tendsto b F (𝓝 B))
    (ineq : ∀ᶠ i in F, a i+η*b i ≤ C) :
    A+η*B ≤ C := by
  by_contra! bad
  let ε := (A+η*B-C)/3
  have ep : 0 < ε := by dsimp [ε]; linarith
  have R := lsc (A-ε) (sub_lt_self _ ep)
  have T := (((tendsto_const_nhds (x:=η)).mul lim).eventually
    (Ioi_mem_nhds (sub_lt_self (η*B) ep)))
  have ex : ∀ᶠ i in F, False := by
    filter_upwards [R,T,ineq] with i hi hj hk
    change η*B-ε < η*b i at hj
    dsimp [ε] at hi hj
    linarith
  obtain ⟨_,h⟩ := ex.exists
  exact h

theorem weak_evi_remove_energy_and_parameter
    {B : ℝ → ℝ → ℝ} {A : ℝ → ℝ → ℝ} {a b : ℝ → ℝ} {C L : ℝ}
    (lsc : ∀ η > 0, ∀ r < a η, ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), r ≤ A η δ)
    (limδ : ∀ η > 0, Tendsto (B η) (𝓝[>] (0:ℝ)) (𝓝 (b η)))
    (limη : Tendsto b (𝓝[>] (0:ℝ)) (𝓝 L))
    (bound : ∀ η > 0, ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), A η δ+η*B η δ ≤ C)
    (minimal : ∀ η > 0, C ≤ a η) : L ≤ 0 := by
  have hp : ∀ᶠ η : ℝ in 𝓝[>] (0:ℝ), 0 < η := self_mem_nhdsWithin
  apply le_of_tendsto limη
  refine hp.mono fun η hη ↦ ?_
  have E := weak_evi_pass_lower_limit (lsc η hη) (limδ η hη) (bound η hη)
  have R : η*b η ≤ 0 := by linarith only [E,minimal η hη]
  exact nonpos_of_mul_nonpos_right R hη

#print axioms weak_evi_remove_energy_and_parameter
end WassersteinHarmonicMapUniqueness
