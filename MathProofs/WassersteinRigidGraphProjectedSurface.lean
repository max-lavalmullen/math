import MathProofs.WassersteinRigidEpigraph
import MathProofs.WassersteinRellichSmoothEpigraph
import MathProofs.WassersteinProjectedSurfaceDomination
import MathProofs.WassersteinSmoothGraphTangentNormal

/-! Ambient projected volume from the same rigid smooth chart as the Rellich flux
    is dominated by the exact Hausdorff surface measure, with a dimension-only Haar
    normalizing constant. -/
open Set Metric MeasureTheory MeasureTheory.Measure InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure X)

def rigidRellichGraph (i : Fin (d+1)) (R : E ≃ₗᵢ[ℝ] E) (a : E) (g : X → ℝ) (x : X) : E :=
  sobRigidHomeomorph R a (rellichGraphPoint i g x)

def rigidRellichProjection (i : Fin (d+1)) (R : E ≃ₗᵢ[ℝ] E) (a : E) (x : E) : X :=
  ((rellichVerticalSplit i).symm ((sobRigidHomeomorph R a).symm x)).1

theorem rigidRellichProjection_lipschitz (i : Fin (d+1)) (R : E ≃ₗᵢ[ℝ] E) (a : E) :
    LipschitzWith 1 (rigidRellichProjection i R a) := by
  let A := rellichVerticalSplit i
  let T := sobRigidHomeomorph R a
  have hT := sobRigidHomeomorph_isometry R a
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul]
  change dist (A.symm (T.symm x)).1 (A.symm (T.symm y)).1 ≤ dist x y
  rw [dist_eq_norm]
  have H := rellichVerticalSplit_norm_fst_le i (A.symm (T.symm x)-A.symm (T.symm y))
  change ‖(A.symm (T.symm x)).1-(A.symm (T.symm y)).1‖ ≤
    ‖A (A.symm (T.symm x)-A.symm (T.symm y))‖ at H
  rw [map_sub,A.apply_symm_apply,A.apply_symm_apply] at H
  calc
    _ ≤ ‖T.symm x - T.symm y‖ := H
    _ = dist (T.symm x) (T.symm y) := (dist_eq_norm ..).symm
    _ = dist x y := by
      have H' : dist (T (T.symm x)) (T (T.symm y)) = dist (T.symm x) (T.symm y) :=
        hT.dist_eq (T.symm x) (T.symm y)
      rw [T.apply_symm_apply,T.apply_symm_apply] at H'
      exact H'.symm

theorem rigidRellichProjection_graph (i : Fin (d+1)) (R : E ≃ₗᵢ[ℝ] E) (a : E)
    (g : X → ℝ) (x : X) :
    rigidRellichProjection i R a (rigidRellichGraph i R a g x) = x := by
  simp [rigidRellichProjection,rigidRellichGraph,rellichGraphPoint]

theorem rigidRellichGraph_continuous (i : Fin (d+1)) (R : E ≃ₗᵢ[ℝ] E) (a : E)
    {g : X → ℝ} (gc : Continuous g) : Continuous (rigidRellichGraph i R a g) :=
  (sobRigidHomeomorph R a).continuous.comp
    ((rellichVerticalSplit i).continuous.comp (continuous_id.prodMk gc))

set_option maxHeartbeats 1800000 in
theorem rigidRellichGraph_projected_volume_le_surface :
    ∃ K : ℝ≥0, 0 < K ∧ ∀ (i : Fin (d+1)) (R : E ≃ₗᵢ[ℝ] E) (a : E)
      (g : X → ℝ), Continuous g → ∀ (S : Set X) (V : Set E),
      rigidRellichGraph i R a g '' S ⊆ V →
      K • (((ℒ).restrict S).map (rigidRellichGraph i R a g)) ≤ (μH[(d:ℝ)] : Measure E).restrict V := by
  let K := addHaarScalarFactor (μH[(Module.finrank ℝ X : ℝ)] : Measure X) ℒ
  have K0 : 0 < K := addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have eH : (μH[(d:ℝ)] : Measure X) = K • ℒ := by
    calc
      (μH[(d:ℝ)] : Measure X) = μH[(Module.finrank ℝ X : ℝ)] := by rw [finrank_euclideanSpace_fin]
      _ = K • ℒ := isAddLeftInvariant_eq_smul (μH[(Module.finrank ℝ X : ℝ)] : Measure X) ℒ
  refine ⟨K,K0,?_⟩
  intro i R a g gc S V hV
  have J := hausdorff_map_restrict_le_of_lipschitz_left_inverse
    (rigidRellichGraph_continuous i R a gc).measurable (rigidRellichProjection_lipschitz i R a)
    (s := S) (fun x _ => rigidRellichProjection_graph i R a g x) (a := (d:ℝ)) (by positivity)
  rw [eH,Measure.restrict_smul, Measure.map_smul] at J
  exact J.trans (Measure.restrict_mono_set _ hV)

#print axioms rigidRellichProjection_lipschitz
#print axioms rigidRellichGraph_projected_volume_le_surface
end
end WassersteinHarmonicMapUniqueness
