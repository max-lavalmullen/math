import MathProofs.PersuasionRelativeErosion
import MathProofs.PersuasionRelevantRestriction

/-! Uniform reference erosion: all weak feasible schemes can be mixed
into the learned direct feasible set with exact row sums, including
columns that were originally zero. -/
namespace JointPriorBiasPersuasion
open Set Metric
open scoped BigOperators
noncomputable section

variable {I A : Type*} [Fintype I] [Fintype A] [Nonempty I]

def learnedDirectSet (Q : A → Set (I → ℝ)) : Set (A → I → ℝ) :=
  {x | DirectRows x ∧ ∀ a, columnTotal (x a)=0 ∨ normalizedColumn (x a)∈Q a}

private theorem positive_finite_uniform {V : Type*} [Fintype V] (f : V → ℝ)
    (hf : ∀ v, 0<f v) : ∃ c>0, ∀ v, c≤f v := by
  classical
  suffices H : ∀ s : Finset V, ∃ c>0, ∀ v∈s, c≤f v by
    obtain ⟨c,hc,h⟩ := H Finset.univ
    exact ⟨c,hc,fun v ↦ h v (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | insert a s ha ih =>
    obtain ⟨c,hc,h⟩ := ih
    refine ⟨min c (f a),lt_min hc (hf a),fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h i hi)

theorem fixed_reference_uniform_learned_mixture (μ : I → ℝ) (α : ℝ) (u : A → I → ℝ)
    {y : A → I → ℝ} (hy : y∈strictDirectSet μ α u) :
    ∃ c>0, ∀ (Q : A → Set (I → ℝ)), (∀ a, Convex ℝ (Q a) ∧ IsClosed (Q a) ∧ (Q a).Nonempty ∧
      Q a⊆likelihoodSimplex I) → ∀ ε>0,
      (∀ a v, v∈weakCell μ α u a → ∃ q∈Q a, ‖v-q‖≤ε) →
      ∀ e : ℝ, 0<e → e≤1 → ε≤e*c → ∀ x∈weakDirectSet μ α u,
        (fun a ↦ (1-e) • x a+e • y a)∈learnedDirectSet Q := by
  have hRef (a : A) := normalized_strict_reference_ball μ (y a) α u a (hy.2.1 a) (hy.2.2 a)
  choose r hr hball using hRef
  let k (a : A) := columnTotal (y a)/(Fintype.card I:ℝ)*r a
  have hcI : (0:ℝ)<Fintype.card I := by exact_mod_cast Fintype.card_pos
  obtain ⟨c,hc,hcmin⟩ := positive_finite_uniform k (fun a ↦
    mul_pos (div_pos (columnTotal_pos (hy.2.1 a)) hcI) (hr a))
  refine ⟨c,hc,fun Q hQ ε hε hab e he he1 hbudget x hx ↦ ?_⟩
  let z := fun a ↦ (1-e) • x a+e • y a
  have hyw := strictDirectSet_subset_weak μ α u hy
  have hz := strict_direct_mix μ α e u hx.1 hy.1 hx.2 hy.2.1 hy.2.2 he he1
  change z∈learnedDirectSet Q
  refine ⟨hz.1,fun a ↦ Or.inr ?_⟩
  obtain ⟨hconv,hclosed,hne,hsub⟩ := hQ a
  apply direct_mix_column_in_learned_cell μ α e u a x y hx.1 hy.1 (hx.2 a) (hyw.2 a)
    (hy.2.1 a) he he1 hconv hclosed hne hsub (hr a) hε (hball a) (hab a)
  have h := hbudget.trans (mul_le_mul_of_nonneg_left (hcmin a) he.le)
  unfold k at h
  convert h using 1 <;> ring

theorem learned_direct_feasibility_sound (μ : I → ℝ) (α : ℝ) (u : A → I → ℝ)
    (Q : A → Set (I → ℝ)) (hQ : ∀ a, Q a⊆weakCell μ α u a) :
    learnedDirectSet Q⊆weakDirectSet μ α u := by
  intro x hx
  refine ⟨hx.1,fun a ↦ ?_⟩
  rcases hx.2 a with hzero | hq
  · have hz : x a=0 := by
      funext i
      exact le_antisymm
        ((Finset.single_le_sum (fun j _ ↦ hx.1.1 a j) (Finset.mem_univ i)).trans_eq hzero)
        (hx.1.1 a i)
    rw [hz]
    intro b
    simp [receiverLikelihoodScore]
  · by_cases hzero : columnTotal (x a)=0
    · have hz : x a=0 := by
        funext i
        exact le_antisymm
          ((Finset.single_le_sum (fun j _ ↦ hx.1.1 a j) (Finset.mem_univ i)).trans_eq hzero)
          (hx.1.1 a i)
      rw [hz]
      intro b
      simp [receiverLikelihoodScore]
    · exact (normalized_weaklyWins_iff μ (x a) α u a
        (lt_of_le_of_ne (columnTotal_nonneg (hx.1.1 a)) (Ne.symm hzero))).1 ((hQ a hq).2)

#print axioms fixed_reference_uniform_learned_mixture
#print axioms learned_direct_feasibility_sound

end
end JointPriorBiasPersuasion
