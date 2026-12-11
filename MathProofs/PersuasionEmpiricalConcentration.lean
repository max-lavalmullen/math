import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic

/-! Coordinatewise and empirical-state Hoeffding bounds on the actual sample means. -/

namespace JointPriorBiasPersuasion
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]


theorem bounded_empirical_hoeffding (X : ℕ → Ω → ℝ)
    (hI : iIndepFun X μ) (hM : ∀ j, Measurable (X j))
    (hB : ∀ j ω, X j ω ∈ Icc (0:ℝ) 1) (m : ℝ)
    (hE : ∀ j, ∫ ω, X j ω ∂μ = m) {n : ℕ} (hn : 0 < n) {e : ℝ} (he : 0 ≤ e) :
    μ.real {ω | e ≤ |(∑ j ∈ Finset.range n, X j ω)/(n:ℝ)-m|} ≤
      2 * Real.exp (-2*(n:ℝ)*e^2) := by
  let Y (j : ℕ) (ω : Ω) : ℝ := X j ω-m
  let Z (j : ℕ) (ω : Ω) : ℝ := -(X j ω-m)
  have hYI : iIndepFun Y μ := hI.comp (fun _ x ↦ x-m) fun _ ↦ measurable_id.sub_const _
  have hZI : iIndepFun Z μ := hI.comp (fun _ x ↦ -(x-m)) fun _ ↦ (measurable_id.sub_const _).neg
  have hY (j : ℕ) : HasSubgaussianMGF (Y j) (1/4) μ := by
    have h := hasSubgaussianMGF_of_mem_Icc (hM j).aemeasurable (ae_of_all μ (hB j))
    rw [hE j] at h
    convert h using 1 <;> norm_num
  have hZ (j : ℕ) : HasSubgaussianMGF (Z j) (1/4) μ := by
    convert (hY j).neg using 1
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ht : 0 ≤ (n:ℝ)*e := mul_nonneg hn'.le he
  have h₁ := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hYI (c := 1/4) (n := n)
    (fun j _ ↦ hY j) ht
  have h₂ := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hZI (c := 1/4) (n := n)
    (fun j _ ↦ hZ j) ht
  let U := {ω | (n:ℝ)*e ≤ ∑ j ∈ Finset.range n, Y j ω}
  let L := {ω | (n:ℝ)*e ≤ ∑ j ∈ Finset.range n, Z j ω}
  have hsub : {ω | e ≤ |(∑ j ∈ Finset.range n, X j ω)/(n:ℝ)-m|} ⊆ U ∪ L := by
    intro ω hω
    change e ≤ |(∑ j ∈ Finset.range n, X j ω)/(n:ℝ)-m| at hω
    have hsum : (∑ j ∈ Finset.range n, Y j ω) = (∑ j ∈ Finset.range n, X j ω)-(n:ℝ)*m := by
      simp [Y, Finset.sum_sub_distrib]
    have hzsum : (∑ j ∈ Finset.range n, Z j ω) = -(∑ j ∈ Finset.range n, Y j ω) := by
      simp [Z,Y]
    have habs := le_abs.mp hω
    rcases habs with h | h
    swap
    · right
      change (n:ℝ)*e ≤ ∑ j ∈ Finset.range n, Z j ω
      rw [hzsum,hsum]
      have h' : (∑ j ∈ Finset.range n, X j ω)/(n:ℝ) ≤ m-e := by linarith
      have hh := (div_le_iff₀ hn').1 h'
      nlinarith
    · left
      change (n:ℝ)*e ≤ ∑ j ∈ Finset.range n, Y j ω
      rw [hsum]
      have h' : m+e ≤ (∑ j ∈ Finset.range n, X j ω)/(n:ℝ) := by linarith
      have hh := (le_div_iff₀ hn').1 h'
      nlinarith
  have heq : -((n:ℝ)*e)^2/(2*(n:ℝ)*((1/4 : NNReal):ℝ)) = -2*(n:ℝ)*e^2 := by
    norm_num
    field_simp [hn'.ne']
    ring
  rw [heq] at h₁ h₂
  calc
    _ ≤ μ.real (U ∪ L) := measureReal_mono hsub
    _ ≤ μ.real U + μ.real L := measureReal_union_le _ _
    _ ≤ _ := by linarith [add_le_add h₁ h₂]

variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

def stateIndicator (i : I) (s : I) : ℝ := ({i} : Set I).indicator (fun _ ↦ 1) s

def empiricalState (S : ℕ → Ω → I) (n : ℕ) (ω : Ω) (i : I) : ℝ :=
  (∑ j ∈ Finset.range n, stateIndicator i (S j ω))/(n:ℝ)

theorem empirical_state_hoeffding (S : ℕ → Ω → I)
    (hsI : iIndepFun S μ) (hsM : ∀ j, Measurable (S j))
    (p : I → ℝ) (hp : ∀ j i, μ.real {ω | S j ω = i} = p i)
    {n : ℕ} (hn : 0 < n) {e : ℝ} (he : 0 ≤ e) :
    μ.real {ω | ∃ i, e ≤ |empiricalState S n ω i-p i|} ≤
      2*(Fintype.card I : ℝ)*Real.exp (-2*(n:ℝ)*e^2) := by
  classical
  have hM (i : I) : Measurable (stateIndicator i) :=
    measurable_const.indicator (measurableSet_singleton i)
  have hcoord (i : I) : μ.real {ω | e ≤ |empiricalState S n ω i-p i|} ≤
      2 * Real.exp (-2*(n:ℝ)*e^2) := by
    apply bounded_empirical_hoeffding (fun j ω ↦ stateIndicator i (S j ω))
      (hsI.comp (fun _ ↦ stateIndicator i) (fun _ ↦ hM i))
      (fun j ↦ (hM i).comp (hsM j)) (m := p i) (hn := hn) (he := he)
    · intro j ω
      by_cases h : S j ω = i <;> simp [stateIndicator,h]
    · intro j
      have hm : MeasurableSet {ω | S j ω = i} := (hsM j) (measurableSet_singleton i)
      change (∫ ω, stateIndicator i (S j ω) ∂μ) = p i
      rw [show (fun ω ↦ stateIndicator i (S j ω)) =
        ({ω | S j ω = i} : Set Ω).indicator (fun _ ↦ 1) by
          funext ω
          by_cases h : S j ω = i <;> simp [stateIndicator,h]]
      change (∫ ω, ({ω | S j ω = i} : Set Ω).indicator (1 : Ω → ℝ) ω ∂μ) = p i
      rw [integral_indicator_one hm, hp j i]
  let E (i : I) := {ω | e ≤ |empiricalState S n ω i-p i|}
  rw [show {ω | ∃ i, e ≤ |empiricalState S n ω i-p i|} = ⋃ i, E i by ext ω; simp [E]]
  calc
    _ ≤ ∑ i, μ.real (E i) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _ : I, (2*Real.exp (-2*(n:ℝ)*e^2)) := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = _ := by simp; ring

#print axioms bounded_empirical_hoeffding
#print axioms empirical_state_hoeffding

end
end JointPriorBiasPersuasion
