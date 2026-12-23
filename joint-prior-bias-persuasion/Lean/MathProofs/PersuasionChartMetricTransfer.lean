import MathProofs.PersuasionSimplexChart
import MathProofs.PersuasionLearnedDirectFeasibility

/-! Lift certified chart approximations back to the actual likelihood
columns. Omission of the sum-to-one coordinate changes the distance
only by an explicit fixed dimensional factor. -/
namespace JointPriorBiasPersuasion
open Set Metric
open scoped BigOperators
noncomputable section

theorem lift_likelihood_dist_le {d : ℕ} (x y : Fin d → ℝ) :
    dist (liftLikelihoodCoordinates x) (liftLikelihoodCoordinates y)≤((d:ℝ)+1)*dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  have hB : 0≤((d:ℝ)+1)*‖x-y‖ := by positivity
  apply (pi_norm_le_iff_of_nonneg hB).2
  intro j
  refine Fin.cases ?_ ?_ j
  · change ‖liftLikelihoodCoordinates x 0-liftLikelihoodCoordinates y 0‖≤_
    rw [liftLikelihoodCoordinates_zero,liftLikelihoodCoordinates_zero,
      show (1-∑ i,x i)-(1-∑ i,y i) = (∑ i,y i)-(∑ i,x i) by ring,
      ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i,‖y i-x i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin d,‖x-y‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_sub_rev]
        exact norm_le_pi_norm (x-y) i
      _ ≤ ((d:ℝ)+1)*‖x-y‖ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        nlinarith [norm_nonneg (x-y)]
  · intro i
    change ‖liftLikelihoodCoordinates x i.succ-liftLikelihoodCoordinates y i.succ‖≤_
    rw [liftLikelihoodCoordinates_succ,liftLikelihoodCoordinates_succ]
    exact (norm_le_pi_norm (x-y) i).trans (by nlinarith [norm_nonneg (x-y)])

theorem lift_likelihood_continuous (d : ℕ) : Continuous (@liftLikelihoodCoordinates d) := by
  apply LipschitzWith.continuous (K:=⟨(d:ℝ)+1,by positivity⟩)
  exact LipschitzWith.of_dist_le_mul lift_likelihood_dist_le

theorem lift_preserves_convex_combinations {d : ℕ} (x y : Fin d → ℝ) (a b : ℝ)
    (hab : a+b=1) :
    liftLikelihoodCoordinates (a • x+b • y)=a • liftLikelihoodCoordinates x+b • liftLikelihoodCoordinates y := by
  funext j
  refine Fin.cases ?_ ?_ j
  · change liftLikelihoodCoordinates (a • x+b • y) 0 =
      a*liftLikelihoodCoordinates x 0+b*liftLikelihoodCoordinates y 0
    rw [liftLikelihoodCoordinates_zero,liftLikelihoodCoordinates_zero,liftLikelihoodCoordinates_zero]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    linarith
  · intro i
    simp only [liftLikelihoodCoordinates_succ,Pi.add_apply,Pi.smul_apply]

theorem learned_chart_lift_properties {d : ℕ} {Q : Set (Fin d → ℝ)}
    (hQ : Q⊆coordinateSimplex d) (hc : Convex ℝ Q) (hp : IsCompact Q) (hn : Q.Nonempty) :
    Convex ℝ (liftLikelihoodCoordinates '' Q) ∧ IsCompact (liftLikelihoodCoordinates '' Q) ∧
      (liftLikelihoodCoordinates '' Q).Nonempty ∧
        liftLikelihoodCoordinates '' Q ⊆ likelihoodSimplex (Fin (d+1)) := by
  refine ⟨?_,hp.image (lift_likelihood_continuous d),hn.image _,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
    exact ⟨_,hc hx hy ha hb hab,lift_preserves_convex_combinations x y a b hab⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (lift_mem_likelihoodSimplex_iff x).2 (hQ hx)

theorem learned_chart_lift_distance_bound {A : Type*} {d : ℕ}
    (μ : Fin (d+1) → ℝ) (α : ℝ) (u : A → Fin (d+1) → ℝ) (a : A)
    (Q : Set (Fin d → ℝ)) (ε : ℝ)
    (hclose : ∀ v∈weakAffineCell (coordinateSimplex d)
      (fun b ↦ affineCoordinateScore (likelihoodWeights μ α u b)) a,
      ∃ q∈Q, dist v q≤ε) :
    ∀ p∈weakCell μ α u a, ∃ q∈liftLikelihoodCoordinates '' Q,
      ‖p-q‖≤((d:ℝ)+1)*ε := by
  intro p hp
  let v := forgetLikelihoodCoordinate p
  have hv : liftLikelihoodCoordinates v=p := lift_forget_likelihood p hp.1.2
  have hvc : v∈weakAffineCell (coordinateSimplex d)
      (fun b ↦ affineCoordinateScore (likelihoodWeights μ α u b)) a :=
    (chart_weakCell_iff μ α u a v).2 (by rwa [hv])
  obtain ⟨q,hq,hD⟩ := hclose v hvc
  refine ⟨liftLikelihoodCoordinates q,⟨q,hq,rfl⟩,?_⟩
  rw [← hv,← dist_eq_norm]
  exact (lift_likelihood_dist_le v q).trans (mul_le_mul_of_nonneg_left hD (by positivity))

#print axioms lift_likelihood_dist_le
#print axioms learned_chart_lift_properties
#print axioms learned_chart_lift_distance_bound

end
end JointPriorBiasPersuasion
