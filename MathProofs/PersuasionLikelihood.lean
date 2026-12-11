import MathProofs.PersuasionExploitation
import Mathlib.Analysis.Convex.Basic

/-! The exact (not estimated) likelihood-space receiver score and linear
comparison needed for label queries and convex cell reconstruction. -/
namespace JointPriorBiasPersuasion
open Finset Set
noncomputable section

variable {I A : Type*} [Fintype I]

def signalMass (μ q : I → ℝ) : ℝ := ∑ i, μ i*q i

def effectivePosterior (μ q : I → ℝ) (α : ℝ) (i : I) : ℝ :=
  (1-α)*μ i + α*(μ i*q i/signalMass μ q)

def receiverLikelihoodScore (μ q : I → ℝ) (α : ℝ) (u : A → I → ℝ) (a : A) : ℝ :=
  ∑ i, μ i*q i*(α*u a i + (1-α)*(∑ j, μ j*u a j))

theorem receiverLikelihoodScore_eq (μ q : I → ℝ) (α : ℝ) (u : A → I → ℝ) (a : A)
    (hm : 0 < signalMass μ q) :
    receiverLikelihoodScore μ q α u a =
      signalMass μ q * ∑ i, effectivePosterior μ q α i*u a i := by
  let m := signalMass μ q
  let k := ∑ j, μ j*u a j
  have hm' : 0 < m := hm
  change (∑ i, μ i*q i*(α*u a i+(1-α)*k)) =
    m * ∑ i, effectivePosterior μ q α i*u a i
  calc
    _ = (∑ i, α*(μ i*q i*u a i)) + ∑ i, (μ i*q i)*((1-α)*k) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = (∑ i, α*(μ i*q i*u a i)) + ∑ i, m*((1-α)*(μ i*u a i)) := by
      rw [← Finset.sum_mul,← Finset.mul_sum,← Finset.mul_sum]
      rw [← Finset.mul_sum]
      rfl
    _ = _ := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change α*(μ i*q i*u a i)+m*((1-α)*(μ i*u a i)) =
        m*(((1-α)*μ i+α*(μ i*q i/m))*u a i)
      field_simp [hm'.ne'] <;> ring

theorem likelihood_comparison_iff (μ q : I → ℝ) (α : ℝ) (u : A → I → ℝ)
    (a b : A) (hm : 0 < signalMass μ q) :
    receiverLikelihoodScore μ q α u a ≤ receiverLikelihoodScore μ q α u b ↔
      (∑ i, effectivePosterior μ q α i*u a i) ≤ ∑ i, effectivePosterior μ q α i*u b i := by
  rw [receiverLikelihoodScore_eq μ q α u a hm,receiverLikelihoodScore_eq μ q α u b hm]
  constructor
  · intro h
    by_contra! hh
    exact (not_lt_of_ge h) (mul_lt_mul_of_pos_left hh hm)
  · intro h
    exact mul_le_mul_of_nonneg_left h hm.le

def likelihoodSimplex (I : Type*) [Fintype I] : Set (I → ℝ) :=
  {q | (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1}

theorem likelihood_simplex_convex : Convex ℝ (likelihoodSimplex I) := by
  intro p hp q hq a b ha hb hab
  change (∀ i, 0 ≤ a*p i+b*q i) ∧ (∑ i, (a*p i+b*q i)) = 1
  change (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 at hp
  change (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 at hq
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)),?_⟩
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hp.2,hq.2,mul_one,mul_one,hab]

def weakCell (μ : I → ℝ) (α : ℝ) (u : A → I → ℝ) (a : A) : Set (I → ℝ) :=
  {q ∈ likelihoodSimplex I | ∀ b, receiverLikelihoodScore μ q α u b ≤ receiverLikelihoodScore μ q α u a}

theorem likelihood_score_affine (μ p q : I → ℝ) (α c d : ℝ) (u : A → I → ℝ) (a : A) :
    receiverLikelihoodScore μ (c • p + d • q) α u a =
      c * receiverLikelihoodScore μ p α u a + d * receiverLikelihoodScore μ q α u a := by
  let g := fun i => α*u a i + (1-α)*(∑ j, μ j*u a j)
  change (∑ i, μ i*(c • p+d • q) i*g i) =
    c*(∑ i, μ i*p i*g i)+d*(∑ i, μ i*q i*g i)
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem weak_cell_convex (μ : I → ℝ) (α : ℝ) (u : A → I → ℝ) (a : A) :
    Convex ℝ (weakCell μ α u a) := by
  intro p hp q hq c d hc hd hcd
  refine ⟨likelihood_simplex_convex hp.1 hq.1 hc hd hcd,?_⟩
  intro b
  rw [likelihood_score_affine μ p q α c d u a, likelihood_score_affine μ p q α c d u b]
  exact add_le_add (mul_le_mul_of_nonneg_left (hp.2 b) hc) (mul_le_mul_of_nonneg_left (hq.2 b) hd)

theorem likelihood_probe_mem_unit {q : I → ℝ} (hq : q ∈ likelihoodSimplex I) (i : I) :
    q i ∈ Icc (0:ℝ) 1 := by
  refine ⟨hq.1 i,?_⟩
  have H : q i ≤ ∑ j, q j := Finset.single_le_sum (fun j _ => hq.1 j) (Finset.mem_univ i)
  exact hq.2 ▸ H

#print axioms likelihood_comparison_iff
#print axioms weak_cell_convex
end
end JointPriorBiasPersuasion
