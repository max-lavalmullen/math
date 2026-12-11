import MathProofs.PersuasionInwardFit
import MathProofs.PersuasionVolumeCertificate
import Mathlib.MeasureTheory.Measure.Real

/-! The actual Haar volume of the contained homothetic bodies. This
links strict inward candidate construction to the total coverage test. -/
namespace JointPriorBiasPersuasion
open Set MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def contractToward (C : Set E) (seed : E) (θ : ℝ) : Set E :=
  (fun x ↦ (1-θ) • x+θ • seed) '' C

theorem real_volume_contractToward (μ : Measure E) [μ.IsAddHaarMeasure]
    (C : Set E) (seed : E) (θ : ℝ) (hθ : θ≤1) :
    μ.real (contractToward C seed θ)=(1-θ)^Module.finrank ℝ E*μ.real C := by
  have hi : contractToward C seed θ=AffineMap.homothety seed (1-θ) '' C := by
    have hg : (fun x : E ↦ (1-θ) • x+θ • seed) =
        (AffineMap.homothety seed (1-θ) : E → E) := by
      funext x
      rw [AffineMap.homothety_apply]
      change (1-θ) • x+θ • seed=(1-θ) • (x-seed)+seed
      module
    rw [contractToward,hg]
  rw [hi,Measure.real,Measure.addHaar_image_homothety,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hθ) _)]
  rfl

theorem contraction_bound_actual_loss (μ : Measure E) [μ.IsAddHaarMeasure]
    {C Q : Set E} {seed : E} {θ : ℝ}
    (hθ0 : 0≤θ) (hθ : θ≤1) (hfin : μ C≠∞)
    (hsub : contractToward C seed θ⊆Q) (hQ : Q⊆C) :
    μ.real C-μ.real Q≤(Module.finrank ℝ E:ℝ)*θ*μ.real C := by
  have hQfin : μ Q≠∞ := ne_of_lt ((measure_mono hQ).trans_lt (lt_top_iff_ne_top.mpr hfin))
  have h := measureReal_mono hsub hQfin (μ:=μ)
  rw [real_volume_contractToward μ C seed θ hθ] at h
  have hv := (homothetic_relative_volume_loss (Module.finrank ℝ E) hθ0 hθ).2
  have hmul := mul_le_mul_of_nonneg_right hv (show 0≤μ.real C by positivity)
  nlinarith only [h,hmul]

theorem contraction_volume_certificate_passes
    {A : Type*} (μ : Measure E) [μ.IsAddHaarMeasure] (X : Set E)
    (S : Finset A) (C Q : A → Set E) (seed : A → E) {θ ε : ℝ}
    (hθ0 : 0≤θ) (hθ : θ≤1) (hfin : μ X≠∞)
    (hcover : X=⋃ a∈S,C a)
    (hdisj : Set.Pairwise (↑S:Set A) (fun i j ↦ AEDisjoint μ (C i) (C j)))
    (hC : ∀ a∈S, MeasurableSet (C a))
    (hQ : ∀ a∈S, Q a⊆C a)
    (hcontract : ∀ a∈S, contractToward (C a) (seed a) θ⊆Q a)
    (htol : (Module.finrank ℝ E:ℝ)*θ*μ.real X≤ε) :
    μ.real X≤(∑ a∈S, μ.real (Q a))+ε := by
  have sub (a : A) (ha : a∈S) : C a⊆X := by
    rw [hcover]
    exact Set.subset_biUnion_of_mem ha
  have hCf (a : A) (ha : a∈S) : μ (C a)≠∞ :=
    ne_of_lt ((measure_mono (sub a ha)).trans_lt (lt_top_iff_ne_top.mpr hfin))
  have hsum : μ.real X=∑ a∈S, μ.real (C a) := by
    unfold Measure.real
    rw [hcover,measure_biUnion_finset₀ hdisj (fun a ha ↦ (hC a ha).nullMeasurableSet)]
    exact ENNReal.toReal_sum hCf
  have hle : (∑ a∈S, (μ.real (C a)-μ.real (Q a)))≤
      ∑ a∈S, (Module.finrank ℝ E:ℝ)*θ*μ.real (C a) :=
    Finset.sum_le_sum fun a ha ↦ contraction_bound_actual_loss μ hθ0 hθ (hCf a ha) (hcontract a ha) (hQ a ha)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← hsum] at hle
  linarith

#print axioms real_volume_contractToward
#print axioms contraction_bound_actual_loss
#print axioms contraction_volume_certificate_passes

end
end JointPriorBiasPersuasion
