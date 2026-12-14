import MathProofs.WassersteinPatchWeakExtension

/-! Finite local extensions glue to an actual Euclidean weak graph
when the cutoffs sum to one on a neighborhood of every source point. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology ContDiff BigOperators InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

theorem sobLp_finset_sum_apply {I H : Type*} [NormedAddCommGroup H]
    (s : Finset I) (a : I → Lp H 2 ℒ) :
    ∀ᵐ x ∂ℒ, (∑ i ∈ s,a i) x = ∑ i ∈ s,a i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Lp.coeFn_zero H 2 ℒ
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add (a i) (∑ j ∈ s,a j),ih] with x h j
      rw [h,Pi.add_apply,j]

theorem gradient_finset_sum_smooth {I : Type*} (s : Finset I) (χ : I → E → ℝ)
    (sm : ∀ i, ContDiff ℝ ∞ (χ i)) (x : E) :
    gradient (fun y ↦ ∑ i ∈ s,χ i y) x = ∑ i ∈ s,gradient (χ i) x := by
  have d (i : I) : DifferentiableAt ℝ (χ i) x := (sm i).differentiable (by simp) x
  unfold gradient
  rw [fderiv_fun_sum (fun i _ ↦ d i), _root_.map_sum]

theorem sobCut_sum_at {I : Type*} (s : Finset I) (χ : I → E → ℝ)
    (sm : ∀ i, ContDiff ℝ ∞ (χ i)) {f : E → ℝ} {G : E → E} {x : E}
    (one : (fun y ↦ ∑ i ∈ s,χ i y) =ᶠ[𝓝 x] 1) :
    (∑ i ∈ s,sobCutState (χ i) f x) = f x ∧
    (∑ i ∈ s,sobCutGradient (χ i) f G x) = G x := by
  have f₁ : (∑ i ∈ s,χ i x) = 1 := one.eq_of_nhds
  have g₁ : ∑ i ∈ s,gradient (χ i) x = 0 := by
    rw [← gradient_finset_sum_smooth s χ sm]
    unfold gradient
    rw [one.fderiv_eq]
    simp
  constructor
  · simp only [sobCutState,← Finset.sum_mul, f₁,one_mul]
  · simp only [sobCutGradient,Finset.sum_add_distrib,← Finset.sum_smul,← Finset.smul_sum,
      f₁,g₁,one_smul,smul_zero,add_zero]

theorem finite_weak_chart_gluing {I : Type*} [Fintype I] {Ω : Set E} (mo : MeasurableSet Ω)
    (W D : I → Set E) (agree : ∀ i, Ω ∩ W i = D i ∩ W i)
    (extension : ∀ i, weakChartExtension (D i))
    (χ η : I → E → ℝ)
    (cχ : ∀ i, ContDiff ℝ ∞ (χ i)) (pχ : ∀ i, HasCompactSupport (χ i))
    (sχ : ∀ i, tsupport (χ i) ⊆ W i)
    (cη : ∀ i, ContDiff ℝ ∞ (η i)) (pη : ∀ i, HasCompactSupport (η i))
    (sη : ∀ i, tsupport (η i) ⊆ W i)
    (oneη : ∀ i x, x ∈ tsupport (χ i) → η i =ᶠ[𝓝 x] 1)
    (oneχ : ∀ x ∈ Ω, (fun y ↦ ∑ i,χ i y) =ᶠ[𝓝 x] 1)
    {f : E → ℝ} {G : E → E} (mf : MemLp f 2 ℒ) (mg : MemLp G 2 ℒ)
    (weak : ∀ z : E, weakDirectionalDerivative ℒ Ω z f (directionGrad G z)) :
    ∃ b : zeroDirichletGraph (Set.univ : Set E),
      (∀ᵐ x ∂(ℒ).restrict Ω, b.val.1 x = f x) ∧
      (∀ᵐ x ∂(ℒ).restrict Ω, b.val.2 x = G x) := by
  classical
  choose a ae₁ ae₂ using fun i ↦ localized_weak_chart_pair_extension mo (agree i)
    (extension i) mf mg weak (cχ i) (pχ i) (sχ i) (cη i) (pη i) (sη i) (oneη i)
  let b : zeroDirichletGraph (Set.univ : Set E) := ∑ i,a i
  have bval : b.val = ∑ i,(a i).val := _root_.map_sum (zeroDirichletGraph (Set.univ : Set E)).subtype a _
  have e₁ : b.val.1 = ∑ i,(a i).val.1 := by rw [bval,Prod.fst_sum]
  have e₂ : b.val.2 = ∑ i,(a i).val.2 := by rw [bval,Prod.snd_sum]
  have msub : (ℒ).restrict Ω ≤ ℒ := Measure.restrict_le_self
  have hΩ : ∀ᵐ x ∂(ℒ).restrict Ω, x ∈ Ω := ae_restrict_mem mo
  have sum₁ : ∀ᵐ x ∂(ℒ).restrict Ω, b.val.1 x = ∑ i,(a i).val.1 x := by
    rw [e₁]; exact ae_mono msub (sobLp_finset_sum_apply _ _)
  have sum₂ : ∀ᵐ x ∂(ℒ).restrict Ω, b.val.2 x = ∑ i,(a i).val.2 x := by
    rw [e₂]; exact ae_mono msub (sobLp_finset_sum_apply _ _)
  have ae₁' : ∀ᵐ x ∂(ℒ).restrict Ω, ∀ i,(a i).val.1 x = sobCutState (χ i) f x := ae_all_iff.mpr ae₁
  have ae₂' : ∀ᵐ x ∂(ℒ).restrict Ω, ∀ i,(a i).val.2 x = sobCutGradient (χ i) f G x := ae_all_iff.mpr ae₂
  refine ⟨b,?_,?_⟩
  · filter_upwards [sum₁,ae₁',hΩ] with x h h' hΩ
    rw [h]
    simp_rw [h']
    exact (sobCut_sum_at Finset.univ χ cχ (f := f) (G := G) (oneχ x hΩ)).1
  · filter_upwards [sum₂,ae₂',hΩ] with x h h' hΩ
    rw [h]
    simp_rw [h']
    exact (sobCut_sum_at Finset.univ χ cχ (f := f) (G := G) (oneχ x hΩ)).2

#print axioms sobLp_finset_sum_apply
#print axioms sobCut_sum_at
#print axioms finite_weak_chart_gluing
end
end WassersteinHarmonicMapUniqueness
