import MathProofs.WassersteinCyclicPotential
import MathProofs.WassersteinOptimalPermutations
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.List.OfFn

/-! From optimality of a quadratic coupling to the actual closed-path
inequalities used in the construction of a supporting potential. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem cyclicPathScore_sum_snoc {n : ℕ} (v : Fin (n+1) → E × E) (z : E) :
    cyclicPathScore (v 0) (List.ofFn (fun i : Fin n ↦ v i.succ)) z =
      ∑ i : Fin (n+1), ⟪@Fin.snoc _ (fun _ ↦ E) (fun j : Fin n ↦ (v j.succ).1) z i-(v i).1,(v i).2⟫_ℝ := by
  induction n with
  | zero => simp [cyclicPathScore,Fin.snoc_zero]
  | succ n ih =>
    rw [List.ofFn_succ,cyclicPathScore,Fin.sum_univ_succ]
    rw [ih (fun i ↦ v i.succ)]
    simp only [Fin.snoc_apply_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    apply Fin.lastCases (motive:=fun i ↦
      @Fin.snoc _ (fun _ ↦ E) (fun j : Fin n ↦ (v j.succ.succ).1) z i - (v i.succ).1 =
      @Fin.snoc _ (fun _ ↦ E) (fun j : Fin (n+1) ↦ (v j.succ).1) z i.succ - (v i.succ).1)
    · simp
    · intro j
      have h : j.castSucc.succ = j.succ.castSucc := by ext; rfl
      rw [Fin.snoc_castSucc]
      apply congrArg (fun x : E ↦ x - (v j.castSucc.succ).1)
      exact ((congrArg (@Fin.snoc _ (fun _ ↦ E) (fun j : Fin (n+1) ↦ (v j.succ).1) z) h).trans
        (@Fin.snoc_castSucc (n+1) (fun _ ↦ E) z (fun j ↦ (v j.succ).1) j.succ)).symm

theorem cyclicPathScore_sum_rotate {n : ℕ} (v : Fin (n+1) → E × E) :
    cyclicPathScore (v 0) (List.ofFn (fun i : Fin n ↦ v i.succ)) (v 0).1 =
      ∑ i : Fin (n+1), ⟪(v (finRotate _ i)).1-(v i).1,(v i).2⟫_ℝ := by
  rw [cyclicPathScore_sum_snoc]
  apply Finset.sum_congr rfl
  intro i _
  have h := congrFun (Fin.snoc_eq_cons_rotate (fun j : Fin n ↦ (v j.succ).1) (v 0).1) i
  have r : @Fin.cons _ (fun _ ↦ E) (v 0).1 (fun j : Fin n ↦ (v j.succ).1) = (fun j ↦ (v j).1) := by
    funext j; refine Fin.cases ?_ (fun k ↦ ?_) j <;> simp
  rw [h,r]

theorem quadratic_permutation_support_to_cyclic {G : Set (E × E)}
    (opt : ∀ (n : ℕ) (σ : Equiv.Perm (Fin (n+1))) (v : Fin (n+1) → E × E),
      (∀ i, v i ∈ G) →
      (∑ i, ‖(v i).1-(v i).2‖^2) ≤ ∑ i, ‖(v i).1-(v (σ i)).2‖^2) :
    CyclicMonotoneCouplingSet G := by
  intro p hp L hL
  let v := @Fin.cons _ (fun _ ↦ E × E) p L.get
  have hv (i : Fin (L.length+1)) : v i ∈ G := by
    refine Fin.cases (by simpa [v] using hp) (fun j ↦ ?_) i
    exact hL _ (List.get_mem _ _)
  let r := finRotate (L.length+1)
  have H := opt L.length r.symm v hv
  have S : (∑ i, ‖(v (r i)).1-(v i).2‖^2) = ∑ i, ‖(v i).1-(v (r.symm i)).2‖^2 := by
    calc
      _ = ∑ i, ‖(v (r i)).1-(v (r.symm (r i))).2‖^2 := by
        apply Finset.sum_congr rfl
        intro i _
        exact congrArg (fun j ↦ ‖(v (r i)).1-(v j).2‖^2) (r.symm_apply_apply i).symm
      _ = _ := Equiv.sum_comp r (fun i ↦ ‖(v i).1-(v (r.symm i)).2‖^2)
  rw [← S] at H
  simp only [norm_sub_sq_real,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at H
  rw [Equiv.sum_comp r (fun i ↦ ‖(v i).1‖^2)] at H
  have path := cyclicPathScore_sum_rotate v
  simp only [v,Fin.cons_zero,Fin.cons_succ,List.ofFn_get] at path
  rw [path]
  simp only [inner_sub_left,Finset.sum_sub_distrib]
  change (∑ i, ⟪(v (r i)).1,(v i).2⟫_ℝ) - ∑ i, ⟪(v i).1,(v i).2⟫_ℝ ≤ 0
  linarith

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem integral_optimal_quadratic_cyclic_support
    {c : BoundedContinuousFunction (E × E) ℝ} {π : Measure (E × E)}
    [IsFiniteMeasure π] {K : Set E}
    (opt : IntegralOptimalCoupling c π) (hs : π.support ⊆ K ×ˢ K)
    (cost : ∀ x ∈ K, ∀ y ∈ K, c (x,y) = ‖x-y‖^2) :
    CyclicMonotoneCouplingSet π.support := by
  apply quadratic_permutation_support_to_cyclic
  intro n σ v hv
  have o := integral_optimal_support_permutation opt σ v hv
  have eq (i j : Fin (n+1)) : c ((v i).1,(v j).2) = ‖(v i).1-(v j).2‖^2 :=
    cost _ (hs (hv i)).1 _ (hs (hv j)).2
  simpa only [← eq] using o

#print axioms cyclicPathScore_sum_rotate
#print axioms quadratic_permutation_support_to_cyclic
#print axioms integral_optimal_quadratic_cyclic_support
end
end WassersteinHarmonicMapUniqueness
