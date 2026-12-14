import MathProofs.WassersteinEuclideanDirichletGraph

/-! An ambient zero-Dirichlet closure does not acquire mass or gradient
outside the source. This is stronger than assuming a boundary value
for a hand-picked representative. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {A F : Type*} [MeasurableSpace A] [NormedAddCommGroup F]
  {μ : Measure A} {S : Set A}

def vectorLpCut (hs : MeasurableSet S) (u : Lp F 2 μ) : Lp F 2 μ :=
  (MemLp.indicator hs (Lp.memLp u)).toLp (S.indicator u)

theorem vectorLpCut_coe (hs : MeasurableSet S) (u : Lp F 2 μ) :
    vectorLpCut hs u =ᵐ[μ] S.indicator u :=
  MemLp.coeFn_toLp _

theorem vectorLpCut_sub (hs : MeasurableSet S) (u v : Lp F 2 μ) :
    vectorLpCut hs (u-v) = vectorLpCut hs u - vectorLpCut hs v := by
  apply Lp.ext
  filter_upwards [vectorLpCut_coe hs (u-v), vectorLpCut_coe hs u, vectorLpCut_coe hs v,
    Lp.coeFn_sub u v, Lp.coeFn_sub (vectorLpCut hs u) (vectorLpCut hs v)] with x h hu hv h1 h2
  rw [h, h2, Pi.sub_apply, hu, hv]
  by_cases hx : x ∈ S
  · simpa only [indicator_of_mem hx] using h1
  · simp [indicator_of_notMem hx]

theorem vectorLpCut_norm_le (hs : MeasurableSet S) (u : Lp F 2 μ) :
    ‖vectorLpCut hs u‖ ≤ ‖u‖ := by
  rw [vectorLpCut, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_indicator_le _)

theorem vectorLpCut_continuous (hs : MeasurableSet S) :
    Continuous (vectorLpCut (F := F) (μ := μ) hs) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← vectorLpCut_sub, NNReal.coe_one, one_mul]
  exact vectorLpCut_norm_le hs _

theorem vectorLpCut_eq_zero_iff (hs : MeasurableSet S) (u : Lp F 2 μ) :
    vectorLpCut hs u = 0 ↔ ∀ᵐ x ∂μ.restrict S, u x = 0 := by
  rw [ae_restrict_iff' hs]
  constructor
  · intro h
    have H := vectorLpCut_coe hs u
    rw [h] at H
    filter_upwards [H, (Lp.coeFn_zero F 2 μ)] with x h₁ h₂ hx
    rwa [indicator_of_mem hx, h₂, Pi.zero_apply, eq_comm] at h₁
  · intro h
    apply Lp.ext
    filter_upwards [h, vectorLpCut_coe hs u, Lp.coeFn_zero F 2 μ] with x h₁ h₂ h₃
    rw [h₂,h₃,Pi.zero_apply]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, h₁ hx]
    · exact indicator_of_notMem hx _

variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "U" => (Lp ℝ 2 ℒ)
local notation "V" => (Lp E 2 ℒ)

theorem zeroDirichletGraph_zero_outside {Ω : Set E} (hΩ : MeasurableSet Ω)
    (u : zeroDirichletGraph Ω) :
    (∀ᵐ x ∂(ℒ).restrict Ωᶜ, u.val.1 x = 0) ∧
    (∀ᵐ x ∂(ℒ).restrict Ωᶜ, u.val.2 x = 0) := by
  let J := {a : U × V | vectorLpCut hΩ.compl a.1 = 0 ∧ vectorLpCut hΩ.compl a.2 = 0}
  have hcJ : IsClosed J :=
    (isClosed_eq ((vectorLpCut_continuous hΩ.compl).comp continuous_fst) continuous_const).inter
      (isClosed_eq ((vectorLpCut_continuous hΩ.compl).comp continuous_snd) continuous_const)
  have hsJ : (smoothScalarGradientGraph Ω : Set (U × V)) ⊆ J := by
    rintro _ ⟨f,hf,hcf,hs,rfl⟩
    change vectorLpCut hΩ.compl ((smooth_test_l2 hf hcf).toLp f) = 0 ∧
      vectorLpCut hΩ.compl ((smooth_gradient_l2 hf hcf).toLp (gradient f)) = 0
    constructor
    · apply (vectorLpCut_eq_zero_iff hΩ.compl _).2
      filter_upwards [ae_restrict_mem (μ := ℒ) hΩ.compl,
        ae_mono Measure.restrict_le_self (smooth_test_l2 hf hcf).coeFn_toLp] with x hx h
      rw [h]
      exact image_eq_zero_of_notMem_tsupport (fun ht ↦ hx (hs ht))
    · apply (vectorLpCut_eq_zero_iff hΩ.compl _).2
      filter_upwards [ae_restrict_mem (μ := ℒ) hΩ.compl,
        ae_mono Measure.restrict_le_self (smooth_gradient_l2 hf hcf).coeFn_toLp] with x hx h
      rw [h]
      unfold gradient
      rw [image_eq_zero_of_notMem_tsupport
        (fun ht ↦ hx (hs (tsupport_fderiv_subset ℝ ht))), map_zero]
  have hh : u.val ∈ J := closure_minimal hsJ hcJ u.property
  exact ⟨(vectorLpCut_eq_zero_iff hΩ.compl _).1 hh.1, (vectorLpCut_eq_zero_iff hΩ.compl _).1 hh.2⟩

#print axioms zeroDirichletGraph_zero_outside
end
end WassersteinHarmonicMapUniqueness
