import Mathlib
namespace MathProofs.SimplexRayPairs
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι]

/-- Every pair with a specified disjoint probability difference has exactly
one common residual measure. Its total mass fixes the admissible scale. -/
theorem ray_residual (a b u v : ι → ℝ)
    (an : ∀ i, 0 ≤ a i) (bn : ∀ i, 0 ≤ b i)
    (asum : ∑ i, a i = 1) (bsum : ∑ i, b i = 1)
    (un : ∀ i, 0 ≤ u i) (vn : ∀ i, 0 ≤ v i)
    (usum : ∑ i, u i = 1) (vsum : ∑ i, v i = 1)
    (disj : ∀ i, u i = 0 ∨ v i = 0) (t : ℝ) (tn : 0 ≤ t) :
    (∀ i, a i - b i = t * (u i - v i)) ↔
      t ≤ 1 ∧ ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ (∑ i, c i = 1-t) ∧
        (∀ i, a i = t*u i+c i ∧ b i = t*v i+c i) := by
  constructor
  · intro h
    let c : ι → ℝ := fun i => a i - t*u i
    have hc : ∀ i, c i = b i-t*v i := by
      intro i
      dsimp [c]
      linarith only [h i]
    have cn : ∀ i, 0 ≤ c i := by
      intro i
      rcases disj i with U | V
      · simp [c, U, an i]
      · rw [hc i, V, mul_zero, sub_zero]
        exact bn i
    have cs : ∑ i, c i = 1-t := by
      dsimp [c]
      rw [sum_sub_distrib, ← mul_sum, asum, usum, mul_one]
    have H : 0 ≤ ∑ i, c i := sum_nonneg (fun i _ => cn i)
    refine ⟨by linarith, c, cn, cs, ?_⟩
    intro i
    constructor
    · simp [c]
    · rw [hc i]
      ring
  · rintro ⟨_, c, _, _, h⟩ i
    rw [(h i).1, (h i).2]
    ring

theorem residual_unique (a u c d : ι → ℝ) (t : ℝ)
    (hc : ∀ i, a i = t*u i+c i) (hd : ∀ i, a i = t*u i+d i) :
    c = d := by
  funext i
  linarith only [hc i, hd i]

/-- The parameter of a disjoint normalized direction equals coefficient TV. -/
theorem ray_total_variation (a b u v : ι → ℝ)
    (un : ∀ i, 0 ≤ u i) (vn : ∀ i, 0 ≤ v i)
    (usum : ∑ i, u i = 1) (vsum : ∑ i, v i = 1)
    (disj : ∀ i, u i = 0 ∨ v i = 0) (t : ℝ)
    (h : ∀ i, a i-b i=t*(u i-v i)) :
    (∑ i, |a i-b i|)/2 = |t| := by
  have E (i : ι) : |u i-v i|=u i+v i := by
    rcases disj i with U | V
    · rw [U, zero_sub, abs_neg, abs_of_nonneg (vn i), zero_add]
    · rw [V, sub_zero, abs_of_nonneg (un i), add_zero]
  simp_rw [h, abs_mul, E, ← mul_sum, sum_add_distrib, usum, vsum]
  ring

/-- The equality direction in law space recovers the coefficient ray
through any nonzero private-coordinate readout. -/
theorem private_ray_iff {α : Type*} (V : ι → α → ℝ)
    (pivot : ι → α) (w : ι → ℝ) (wn : ∀ i, w i ≠ 0)
    (readout : ∀ (a : ι → ℝ) i, (∑ j, a j * V j (pivot i)) = w i * a i)
    (a b u v : ι → ℝ) (t : ℝ) :
    (∀ x, (∑ j, a j * V j x) - (∑ j, b j * V j x) =
      t*((∑ j, u j * V j x)-(∑ j, v j * V j x))) ↔
      (∀ i, a i-b i=t*(u i-v i)) := by
  constructor
  · intro H i
    have R := H (pivot i)
    rw [readout a i, readout b i, readout u i, readout v i] at R
    apply mul_left_cancel₀ (wn i)
    linarith only [R]
  · intro H x
    rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro j _
    calc
      _ = (a j-b j)*V j x := by ring
      _ = _ := by rw [H j]; ring

/-- Unoriented equality pairs are a common residual plus one of two
orientations of a disjoint normalized direction, including the diagonal. -/
theorem ray_pair_classification (a b u v : ι → ℝ)
    (an : ∀ i, 0 ≤ a i) (bn : ∀ i, 0 ≤ b i)
    (asum : ∑ i, a i = 1) (bsum : ∑ i, b i = 1)
    (un : ∀ i, 0 ≤ u i) (vn : ∀ i, 0 ≤ v i)
    (usum : ∑ i, u i = 1) (vsum : ∑ i, v i = 1)
    (disj : ∀ i, u i = 0 ∨ v i = 0) :
    (∃ t : ℝ, ∀ i, a i-b i=t*(u i-v i)) ↔
      ∃ (s : ℝ) (c : ι → ℝ), 0 ≤ s ∧ s ≤ 1 ∧
        (∀ i, 0 ≤ c i) ∧ (∑ i, c i = 1-s) ∧
        ((∀ i, a i=s*u i+c i ∧ b i=s*v i+c i) ∨
         (∀ i, b i=s*u i+c i ∧ a i=s*v i+c i)) := by
  constructor
  · rintro ⟨t,H⟩
    by_cases T : 0 ≤ t
    · obtain ⟨B,c,N,S,C⟩ := (ray_residual a b u v an bn asum bsum un vn usum vsum disj t T).mp H
      exact ⟨t,c,T,B,N,S,Or.inl C⟩
    · have R : ∀ i, b i-a i=(-t)*(u i-v i) := by
        intro i
        linarith only [H i]
      have N : 0 ≤ -t := by linarith
      obtain ⟨B,c,C,S,E⟩ := (ray_residual b a u v bn an bsum asum un vn usum vsum disj (-t) N).mp R
      exact ⟨-t,c,N,B,C,S,Or.inr E⟩
  · rintro ⟨s,c,N,B,cn,cs,H|H⟩
    · refine ⟨s,fun i => ?_⟩
      rw [(H i).1,(H i).2]
      ring
    · refine ⟨-s,fun i => ?_⟩
      rw [(H i).1,(H i).2]
      ring

theorem circuit_ray_iff {α : Type*} (V : ι → α → ℝ)
    (pivot : ι → α) (w : ι → ℝ) (wn : ∀ i, w i ≠ 0)
    (readout : ∀ (a : ι → ℝ) i, (∑ j, a j * V j (pivot i)) = w i * a i)
    (a b u v : ι → ℝ) (C : α → ℝ) (s : ℝ) (sn : s ≠ 0)
    (witness : ∀ x, (∑ j, u j * V j x) - (∑ j, v j * V j x) = s * C x) :
    (∃ t : ℝ, ∀ x, (∑ j, a j * V j x)-(∑ j, b j * V j x)=t*C x) ↔
      (∃ t : ℝ, ∀ i, a i-b i=t*(u i-v i)) := by
  constructor
  · rintro ⟨t,H⟩
    refine ⟨t/s,(private_ray_iff V pivot w wn readout a b u v (t/s)).mp ?_⟩
    intro x
    rw [H x,witness x]
    field_simp [sn] <;> ring
  · rintro ⟨t,H⟩
    refine ⟨t*s,fun x=>?_⟩
    rw [(private_ray_iff V pivot w wn readout a b u v t).mpr H x, witness x]
    ring

#print axioms circuit_ray_iff
#print axioms ray_pair_classification
#print axioms private_ray_iff
#print axioms ray_residual
#print axioms residual_unique
#print axioms ray_total_variation
end
end MathProofs.SimplexRayPairs
