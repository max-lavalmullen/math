import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A strict likelihood comparison for the fixed-mean beta proof.
The integrability hypotheses do not require the test function to be bounded. -/

namespace BetaTails
open MeasureTheory Set

noncomputable section

variable {α : Type*} [MeasurableSpace α]

def oppositeDifference (f g : α → ℝ) (z : α × α) : ℝ :=
  (f z.1 - f z.2) * (g z.2 - g z.1)

theorem oppositeDifference_integral (μ : Measure α) [IsProbabilityMeasure μ]
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    Integrable (oppositeDifference f g) (μ.prod μ) ∧
    (∫ z, oppositeDifference f g z ∂μ.prod μ) =
      2 * ((∫ x, f x ∂μ) * (∫ x, g x ∂μ) - ∫ x, f x * g x ∂μ) := by
  have hon : Integrable (fun _ : α => (1 : ℝ)) μ := integrable_const 1
  have h₁ := hf.mul_prod hg
  have h₂ := hg.mul_prod hf
  have h₃ := hfg.mul_prod hon
  have h₄ := hon.mul_prod hfg
  let a (z : α × α) := f z.1 * g z.2
  let b (z : α × α) := g z.1 * f z.2
  let c (z : α × α) := (f z.1 * g z.1) * 1
  let d (z : α × α) := 1 * (f z.2 * g z.2)
  change Integrable a _ at h₁
  change Integrable b _ at h₂
  change Integrable c _ at h₃
  change Integrable d _ at h₄
  have he : oppositeDifference f g = (a + b) - c - d := by
    funext z
    simp only [oppositeDifference,Pi.add_apply,Pi.sub_apply,a,b,c,d]
    ring
  rw [he]
  refine ⟨((h₁.add h₂).sub h₃).sub h₄,?_⟩
  rw [integral_sub' ((h₁.add h₂).sub h₃) h₄,integral_sub' (h₁.add h₂) h₃,integral_add' h₁ h₂]
  have e₁ : (∫ z, a z ∂μ.prod μ) = (∫ x, f x ∂μ) * (∫ x, g x ∂μ) :=
    integral_prod_mul f g
  have e₂ : (∫ z, b z ∂μ.prod μ) = (∫ x, g x ∂μ) * (∫ x, f x ∂μ) :=
    integral_prod_mul g f
  have e₃ : (∫ z, c z ∂μ.prod μ) = (∫ x, f x * g x ∂μ) := by
    calc
      _ = (∫ x, f x * g x ∂μ) * (∫ _ : α, (1 : ℝ) ∂μ) := integral_prod_mul _ _
      _ = _ := by simp
  have e₄ : (∫ z, d z ∂μ.prod μ) = (∫ x, f x * g x ∂μ) := by
    calc
      _ = (∫ _ : α, (1 : ℝ) ∂μ) * (∫ x, f x * g x ∂μ) := integral_prod_mul _ _
      _ = _ := by simp
  rw [e₁,e₂,e₃,e₄]
  ring

/-- Oppositely ordered likelihood and test functions have nonpositive covariance. -/
theorem opposite_covariance_le (μ : Measure α) [IsProbabilityMeasure μ]
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x => f x * g x) μ)
    {D : Set α} (hmD : MeasurableSet D) (haeD : ∀ᵐ x ∂μ, x ∈ D)
    (horder : ∀ x ∈ D, ∀ y ∈ D, 0 ≤ oppositeDifference f g (x,y)) :
    (∫ x, f x * g x ∂μ) ≤ (∫ x, f x ∂μ) * (∫ x, g x ∂μ) := by
  have hc := oppositeDifference_integral μ hf hg hfg
  have hD : ∀ᵐ z ∂μ.prod μ, z ∈ D ×ˢ D := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hmD.prod hmD)).2
    filter_upwards [haeD] with x hx
    filter_upwards [haeD] with y hy
    exact ⟨hx,hy⟩
  have hnon : 0 ≤ᵐ[μ.prod μ] oppositeDifference f g := by
    filter_upwards [hD] with z hz
    exact horder z.1 hz.1 z.2 hz.2
  have hI := integral_nonneg_of_ae hnon
  rw [hc.2] at hI
  linarith

/-- Strictness follows from strict opposition on any positive-measure rectangle. -/
theorem opposite_covariance_lt (μ : Measure α) [IsProbabilityMeasure μ]
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x => f x * g x) μ)
    {D A B : Set α} (hmD : MeasurableSet D) (haeD : ∀ᵐ x ∂μ, x ∈ D)
    (horder : ∀ x ∈ D, ∀ y ∈ D, 0 ≤ oppositeDifference f g (x,y))
    (hA : 0 < μ A) (hB : 0 < μ B)
    (hstrict : ∀ x ∈ A, ∀ y ∈ B, 0 < oppositeDifference f g (x,y)) :
    (∫ x, f x * g x ∂μ) < (∫ x, f x ∂μ) * (∫ x, g x ∂μ) := by
  have hc := oppositeDifference_integral μ hf hg hfg
  have hD : ∀ᵐ z ∂μ.prod μ, z ∈ D ×ˢ D := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hmD.prod hmD)).2
    filter_upwards [haeD] with x hx
    filter_upwards [haeD] with y hy
    exact ⟨hx,hy⟩
  have hnon : 0 ≤ᵐ[μ.prod μ] oppositeDifference f g := by
    filter_upwards [hD] with z hz
    exact horder z.1 hz.1 z.2 hz.2
  have hs : A ×ˢ B ⊆ Function.support (oppositeDifference f g) := by
    intro z hz
    exact (hstrict z.1 hz.1 z.2 hz.2).ne'
  have hp : 0 < (μ.prod μ) (A ×ˢ B) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos hA.ne' hB.ne'
  have hI := (integral_pos_iff_support_of_nonneg_ae hnon hc.1).2
    (lt_of_lt_of_le hp (measure_mono hs))
  rw [hc.2] at hI
  linarith

theorem oppositeDifference_nonnegative_of_orders {β : Type*} [LinearOrder β]
    {D : Set β} {f g : β → ℝ} (hf : MonotoneOn f D) (hg : AntitoneOn g D)
    {x y : β} (hx : x ∈ D) (hy : y ∈ D) :
    0 ≤ oppositeDifference f g (x,y) := by
  rcases le_total x y with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf hx hy h))
      (sub_nonpos.mpr (hg hx hy h))
  · exact mul_nonneg (sub_nonneg.mpr (hf hy hx h)) (sub_nonneg.mpr (hg hy hx h))

/-- The strict expectation comparison used for exponential tilting.
It applies also to an unbounded increasing likelihood ratio whenever the
original and tilted integrals exist. -/
theorem strict_tilt_expectation {β : Type*} [LinearOrder β] [MeasurableSpace β]
    (μ : Measure β) [IsProbabilityMeasure μ]
    {f g : β → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x => f x * g x) μ)
    (hden : 0 < ∫ x, g x ∂μ)
    {D A B : Set β} (hmD : MeasurableSet D) (haeD : ∀ᵐ x ∂μ, x ∈ D)
    (hfmono : MonotoneOn f D) (hganti : AntitoneOn g D)
    (hA : 0 < μ A) (hB : 0 < μ B)
    (hs : ∀ x ∈ A, ∀ y ∈ B, f x < f y ∧ g y < g x) :
    (∫ x, f x * g x ∂μ) / (∫ x, g x ∂μ) < ∫ x, f x ∂μ := by
  apply (div_lt_iff₀ hden).2
  refine opposite_covariance_lt μ hf hg hfg hmD haeD ?_ hA hB ?_
  · intro x hx y hy
    exact oppositeDifference_nonnegative_of_orders hfmono hganti hx hy
  · intro x hx y hy
    have h := hs x hx y hy
    exact mul_pos_of_neg_of_neg (sub_neg.mpr h.1) (sub_neg.mpr h.2)

#print axioms oppositeDifference_integral
#print axioms opposite_covariance_le
#print axioms opposite_covariance_lt
#print axioms strict_tilt_expectation

end
end BetaTails
