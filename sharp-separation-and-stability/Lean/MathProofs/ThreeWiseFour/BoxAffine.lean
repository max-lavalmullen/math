import Mathlib

namespace MathProofs.ConcaveCoverage.Box
open scoped BigOperators
open Finset
noncomputable section

variable {ι : Type*} [DecidableEq ι]

def AffineInEach (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ (x : ι → ℝ) (i : ι) (a b t : ℝ),
    f (Function.update x i ((1-t)*a+t*b)) =
       (1-t)*f (Function.update x i a)+t*f (Function.update x i b)

theorem nonneg_of_endpoint_pair {f : (ι → ℝ) → ℝ} (hf : AffineInEach f)
    (x : ι → ℝ) (i : ι) (a b : ℝ) (ha : a ≤ x i) (hb : x i ≤ b)
    (h0 : 0 ≤ f (Function.update x i a)) (h1 : 0 ≤ f (Function.update x i b)) :
    0 ≤ f x := by
  by_cases h : a = b
  · have hxi : x i = a := le_antisymm (h ▸ hb : x i ≤ a) ha
    rwa [← hxi, Function.update_eq_self] at h0
  · have hden : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne (le_trans ha hb) h)
    let t : ℝ := (x i-a)/(b-a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) hden.le
    have ht1 : t ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
    have hv : (1-t)*a+t*b = x i := by
      dsimp [t]
      field_simp
      <;> ring
    have hlin := hf x i a b t
    rw [hv, Function.update_eq_self] at hlin
    rw [hlin]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) h0) (mul_nonneg ht0 h1)

theorem nonneg_box_subset {f : (ι → ℝ) → ℝ} (hf : AffineInEach f)
    (a b : ι → ℝ) (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, a i ≤ x i ∧ x i ≤ b i)
    (hc : ∀ y : ι → ℝ, (∀ i ∈ s, y i = a i ∨ y i = b i) →
      (∀ i ∉ s, y i = x i) → 0 ≤ f y) :
    0 ≤ f x := by
  induction s using Finset.induction_on generalizing x with
  | empty => exact hc x (by simp) (by simp)
  | @insert i S hi ih =>
      have hb := hx i (mem_insert_self _ _)
      apply nonneg_of_endpoint_pair hf x i (a i) (b i) hb.1 hb.2
      all_goals
        apply ih
        · intro j hj
          have hne : j ≠ i := fun he => hi (he ▸ hj)
          simpa [Function.update_of_ne hne] using hx j (mem_insert_of_mem hj)
        · intro y hy hyout
          apply hc y
          · intro j hj
            rcases mem_insert.mp hj with hj | hj
            · subst j
              have h := hyout i hi
              simp only [Function.update_self] at h
              first | exact Or.inl h | exact Or.inr h
            · exact hy j hj
          · intro j hj
            have hne : j ≠ i := fun he => hj (he ▸ mem_insert_self i S)
            rw [hyout j (fun hmem => hj (mem_insert_of_mem hmem)), Function.update_of_ne hne]

theorem nonneg_box [Fintype ι] {f : (ι → ℝ) → ℝ} (hf : AffineInEach f)
    (a b x : ι → ℝ) (hx : ∀ i, a i ≤ x i ∧ x i ≤ b i)
    (hc : ∀ y : ι → ℝ, (∀ i, y i = a i ∨ y i = b i) → 0 ≤ f y) :
    0 ≤ f x := by
  exact nonneg_box_subset hf a b univ x (fun i _ => hx i) (fun y hy _ => hc y (fun i => hy i (mem_univ i)))

variable [Fintype ι]

def productCell (S : ι → Bool) (x : ι → ℝ) : ℝ :=
  ∏ j, if S j then x j else 1-x j

theorem affine_productCell (S : ι → Bool) : AffineInEach (productCell S) := by
  intro x i a b t
  let w : ℝ := ∏ j ∈ univ.erase i, if S j then x j else 1-x j
  have aux (z : ℝ) :
      productCell S (Function.update x i z) = (if S i then z else 1-z)*w := by
    unfold productCell
    rw [← mul_prod_erase univ _ (mem_univ i)]
    rw [Function.update_self]
    congr 1
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [aux, aux, aux]
  cases h : S i <;> simp [h] <;> ring

theorem affine_const (c : ℝ) : AffineInEach (fun _ : ι → ℝ => c) := by
  intro x i a b t
  ring

theorem affine_coordinate (j : ι) : AffineInEach (fun x : ι → ℝ => x j) := by
  intro x i a b t
  by_cases h : j=i
  · subst j
    simp
  · simp [Function.update_of_ne h]
    ring

theorem AffineInEach.add {f g : (ι → ℝ) → ℝ}
    (hf : AffineInEach f) (hg : AffineInEach g) :
    AffineInEach (fun x => f x+g x) := by
  intro x i a b t
  simp only [hf x i a b t, hg x i a b t]
  ring

theorem AffineInEach.smul {f : (ι → ℝ) → ℝ} (hf : AffineInEach f) (c : ℝ) :
    AffineInEach (fun x => c*f x) := by
  intro x i a b t
  simp only [hf x i a b t]
  ring

theorem AffineInEach.sub {f g : (ι → ℝ) → ℝ}
    (hf : AffineInEach f) (hg : AffineInEach g) :
    AffineInEach (fun x => f x-g x) := by
  simpa [sub_eq_add_neg] using hf.add (hg.smul (-1))

theorem affine_sum {α : Type*} (S : Finset α) (f : α → (ι → ℝ) → ℝ)
    (hf : ∀ a ∈ S, AffineInEach (f a)) :
    AffineInEach (fun x => ∑ a ∈ S, f a x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (affine_const (ι := ι) 0)
  | @insert a A hA ih =>
      simpa [Finset.sum_insert hA] using
        (hf a (mem_insert_self a A)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

#print axioms nonneg_box
#print axioms affine_productCell
#print axioms affine_sum

end
end MathProofs.ConcaveCoverage.Box
