import MathProofs.WassersteinSmoothGraphComposition
import MathProofs.WassersteinBoundedSmoothScalarCutoff

/-! Uniform boundedness of actual smooth Sobolev graph approximants
without requiring the original ambient extension to preserve the range. -/
open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "A" => (zeroDirichletGraph (Set.univ : Set E))

theorem bounded_smooth_ambient_graph_approximation {Ω : Set E} (u : A) {M : ℝ} (hM : 0 ≤ M)
    (bounded : ∀ᵐ x ∂(ℒ).restrict Ω, ‖u.val.1 x‖ ≤ M) :
    ∃ (w : A) (f : ℕ → E → ℝ)
      (hs : ∀ n, ContDiff ℝ ∞ (f n)) (hc : ∀ n, HasCompactSupport (f n)),
      (⇑w.val.1) =ᵐ[(ℒ).restrict Ω] (⇑u.val.1) ∧
      (⇑w.val.2) =ᵐ[(ℒ).restrict Ω] (⇑u.val.2) ∧
      (∀ n x, ‖f n x‖ ≤ M+1) ∧
      Tendsto (fun n ↦ smoothGraphPair (hs n) (hc n)) atTop (𝓝 w.val) := by
  obtain ⟨q,D,sq,zq,_,rq,bq,lip,identity⟩ := bounded_smooth_identity_cutoff hM
  obtain ⟨w,f,hs,hc,eq,_,rn,L⟩ := composedScalarGraph_sequence u sq lip zq bq rq
  refine ⟨w,f,hs,hc,?_,?_,rn,L⟩
  · have a : (⇑w.val.1) =ᵐ[ℒ] (fun x ↦ q (u.val.1 x)) := by
      rw [eq]
      exact lip.coeFn_compLp zq u.val.1
    filter_upwards [ae_mono Measure.restrict_le_self a,bounded] with x hx hb
    exact hx.trans (identity _ hb).1
  · let c := sq.continuous_deriv (by simp)
    have a : (⇑w.val.2) =ᵐ[ℒ] (fun x ↦ deriv q (u.val.1 x) • u.val.2 x) := by
      rw [eq]
      exact (boundedMultiplier_memLp c bq u.val.1 u.val.2).coeFn_toLp
    filter_upwards [ae_mono Measure.restrict_le_self a,bounded] with x hx hb
    rw [hx,(identity _ hb).2,one_smul]

#print axioms bounded_smooth_ambient_graph_approximation
end
end WassersteinHarmonicMapUniqueness
