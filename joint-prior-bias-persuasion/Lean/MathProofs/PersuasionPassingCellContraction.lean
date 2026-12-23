import MathProofs.PersuasionStrictCertificate
import MathProofs.PersuasionContractionVolume

/-! Arbitrary passing candidates may include receiver ties. Contracting
a full-dimensional candidate toward an interior point gives strictly
winning likelihoods and changes distances by at most the contraction
weight in the normalized chart. -/
namespace JointPriorBiasPersuasion
open Set Metric
noncomputable section

theorem interior_certified_cell_strict {d : ℕ} {J : Type*} [Fintype J]
    (f : J → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (Q : Set (Fin d → ℝ))
    (hsub : Q⊆keepAffineComparisons (coordinateSimplex d) f Finset.univ)
    (seed p : Fin d → ℝ) (hseed : ∀ j, 0<f j seed) (hp : p∈interior Q) :
    ∀ j, 0<f j p := by
  intro j
  by_contra! h
  have h0 : f j p=0 := le_antisymm h ((hsub (interior_subset hp)).2 j (Finset.mem_univ _))
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  let t := r/(2*(‖p-seed‖+1))
  have ht : 0<t := div_pos hr (by positivity)
  let q := p+t • (p-seed)
  have hq : q∈ball p r := by
    rw [mem_ball,dist_eq_norm]
    change ‖p+t • (p-seed)-p‖<r
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le]
    dsimp [t]
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ (by positivity : 0<2*(‖p-seed‖+1))).2
      (by nlinarith [mul_nonneg hr.le (norm_nonneg (p-seed))])
  have hqn := (hsub (interior_subset (hb hq))).2 j (Finset.mem_univ _)
  have he : q=(1-(-t)) • p+(-t) • seed := by
    funext i
    change p i+t*(p i-seed i)=(1-(-t))*p i+(-t)*seed i
    ring
  rw [he,affine_interpolation,h0,mul_zero,zero_add] at hqn
  linarith [mul_pos ht (hseed j)]

theorem passing_cell_contraction_strict_close {d : ℕ} {J : Type*} [Fintype J]
    (f : J → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (Q : Set (Fin d → ℝ))
    (hsub : Q⊆keepAffineComparisons (coordinateSimplex d) f Finset.univ)
    (hQ : Convex ℝ Q) (seed p : Fin d → ℝ) (hseed : ∀ j, 0<f j seed) (hp : p∈interior Q)
    (θ : ℝ) (hθ : 0<θ) (hθ1 : θ≤1) :
    contractToward Q p θ⊆Q ∧ (∀ x∈contractToward Q p θ,∀ j,0<f j x) ∧
      (∀ x∈Q, ∃ y∈contractToward Q p θ,dist x y≤θ) := by
  have hpQ := interior_subset hp
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hQ hx hpQ (sub_nonneg.mpr hθ1) hθ.le (by ring)
  · rintro _ ⟨x,hx,rfl⟩ j
    rw [affine_interpolation]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hθ1) ((hsub hx).2 j (Finset.mem_univ _)))
      (mul_pos hθ (interior_certified_cell_strict f Q hsub seed p hseed hp j))
  · intro x hx
    refine ⟨(1-θ) • x+θ • p,⟨x,hx,rfl⟩,?_⟩
    have h := chart_chord_param_dist_le x p (hsub hx).1 (hsub hpQ).1 0 θ
    simpa [chord,abs_of_nonneg hθ.le] using h

#print axioms interior_certified_cell_strict
#print axioms passing_cell_contraction_strict_close

end
end JointPriorBiasPersuasion
