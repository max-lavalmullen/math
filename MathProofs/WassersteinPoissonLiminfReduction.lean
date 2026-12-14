import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith

/-! Pass the exact weak-energy inequality to the unregularized law.
An extended-real kinetic lower bound suffices; no independent finite
action assumption on the limit is made. -/
open Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem poisson_kinetic_remove_regularization {I : Type*} {l : Filter I} [NeBot l]
    {A : I → ℝ≥0∞} {A₀ : ℝ≥0∞} {b : I → ℝ} {B C ell : ℝ}
    (lsc : A₀ ≤ liminf A l) (fin : ∀ᶠ i in l, A i < ⊤)
    (lim : Tendsto b l (𝓝 B))
    (leq : ∀ᶠ i in l, (A i).toReal+ell*b i ≤ C) :
    A₀ < ⊤ ∧ A₀.toReal+ell*B ≤ C := by
  let U (i : I) := C-ell*b i
  let u := C-ell*B
  have lU : Tendsto U l (𝓝 u) := tendsto_const_nhds.sub (tendsto_const_nhds.mul lim)
  have eu : ∀ᶠ i in l, (A i).toReal ≤ U i := by
    filter_upwards [leq] with i hi
    exact le_sub_iff_add_le.mpr hi
  have nU : 0 ≤ u :=
    ge_of_tendsto lU (eu.mono fun _ h ↦ ENNReal.toReal_nonneg.trans h)
  have al : ∀ᶠ i in l, A i ≤ ENNReal.ofReal (U i) := by
    filter_upwards [fin,eu] with i hi h
    exact (ENNReal.ofReal_toReal hi.ne).symm.le.trans (ENNReal.ofReal_le_ofReal h)
  have L : Tendsto (fun i ↦ ENNReal.ofReal (U i)) l (𝓝 (ENNReal.ofReal u)) :=
    (ENNReal.continuous_ofReal.tendsto u).comp lU
  have K := liminf_le_liminf (f:=l) al
  rw [L.liminf_eq] at K
  have Cmp := lsc.trans K
  have hA := ENNReal.toReal_mono ENNReal.ofReal_ne_top Cmp
  rw [ENNReal.toReal_ofReal nU] at hA
  exact ⟨Cmp.trans_lt ENNReal.ofReal_lt_top,le_sub_iff_add_le.mp hA⟩

theorem poisson_kinetic_scalar_comparison {A : ℝ → ℝ → ℝ≥0∞} {A₀ : ℝ → ℝ≥0∞}
    {b : ℝ → ℝ → ℝ} {B : ℝ → ℝ} {C L : ℝ}
    (lsc : ∀ ell > 0, A₀ ell ≤ liminf (A ell) (𝓝[>] (0:ℝ)))
    (fin : ∀ ell > 0, ∀ᶠ δ : ℝ in 𝓝[>] 0, A ell δ < ⊤)
    (limδ : ∀ ell > 0, Tendsto (b ell) (𝓝[>] (0:ℝ)) (𝓝 (B ell)))
    (limell : Tendsto B (𝓝[>] (0:ℝ)) (𝓝 L))
    (leq : ∀ ell > 0, ∀ᶠ δ : ℝ in 𝓝[>] 0, (A ell δ).toReal+ell*b ell δ ≤ C)
    (minimal : ∀ ell > 0, A₀ ell < ⊤ → C ≤ (A₀ ell).toReal) :
    L ≤ 0 := by
  have pos : ∀ᶠ ell : ℝ in 𝓝[>] 0, 0 < ell := self_mem_nhdsWithin
  apply le_of_tendsto limell
  filter_upwards [pos] with ell l0
  obtain ⟨hf,h⟩ := poisson_kinetic_remove_regularization
    (lsc ell l0) (fin ell l0) (limδ ell l0) (leq ell l0)
  exact nonpos_of_mul_nonpos_right (by linarith [minimal ell l0 hf] : ell*B ell ≤ 0) l0

#print axioms poisson_kinetic_remove_regularization
#print axioms poisson_kinetic_scalar_comparison
end
end WassersteinHarmonicMapUniqueness
