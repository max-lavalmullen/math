import MathProofs.WassersteinLocalizedDQEnergy
import MathProofs.WassersteinDirichletScalarDQBound
import MathProofs.WassersteinWeightedL2Integrals

/-! Remove auxiliary integrability hypotheses and obtain a bound uniform
in the nonzero tangential step size. -/
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "V" => (Lp E 2 ℒ)

theorem graphDQGrad_memLp {G : Set E} (u : zeroDirichletGraph G) (p : E) (k : ℝ) :
    MemLp (graphDQGrad u p k) 2 ℒ :=
  (((Lp.memLp u.val.2).comp_measurePreserving (measurePreserving_add_right ℒ p)).sub
    (Lp.memLp u.val.2)).const_smul k

theorem graphDQValue_memLp {G : Set E} (u : zeroDirichletGraph G) (p : E) (k : ℝ) :
    MemLp (graphDQValue u p k) 2 ℒ :=
  (((Lp.memLp u.val.1).comp_measurePreserving (measurePreserving_add_right ℒ p)).sub
    (Lp.memLp u.val.1)).const_smul k

theorem graphDQValue_integral_sq {G : Set E} (u : zeroDirichletGraph G)
    (z : E) {t : ℝ} (ht : t ≠ 0) :
    (∫ x, graphDQValue u (t • z) t⁻¹ x ^ 2 ∂ℒ) ≤ (‖z‖ * ‖u.val.2‖)^2 := by
  let h := graphDQValue_memLp u (t • z) t⁻¹
  have he : h.toLp _ = scalarDQLp t z u.val.1 := by
    simp only [scalarDQLp,directionalTranslate]
    apply Lp.ext
    let P := Lp.compMeasurePreserving (fun x : E => x+t•z)
      (measurePreserving_add_right ℒ (t•z)) u.val.1
    have pe : ⇑P =ᵐ[ℒ] fun x => u.val.1 (x+t•z) :=
      Lp.coeFn_compMeasurePreserving u.val.1 (measurePreserving_add_right ℒ (t•z))
    filter_upwards [h.coeFn_toLp,pe,Lp.coeFn_sub P u.val.1,Lp.coeFn_smul t⁻¹ (P-u.val.1)]
      with x hx hp hd hk
    change h.toLp _ x = (t⁻¹ • (P-u.val.1)) x
    rw [hx,hk]
    change _ = t⁻¹ * (P-u.val.1) x
    rw [hd]
    change _ = t⁻¹ * (P x-u.val.1 x)
    rw [hp]
    rfl
  have hi := vector_norm_sq_eq_integral h
  simp_rw [Real.norm_eq_abs,sq_abs] at hi
  rw [← hi,he]
  exact pow_le_pow_left₀ (norm_nonneg _) (zeroDirichletGraph_scalarDQ_norm u z t ht) 2

set_option maxHeartbeats 1550000 in
theorem uniform_dirichlet_DQ_energy {G S D : Set E} (u : zeroDirichletGraph G)
    (F : V) (A : E → E →L[ℝ] E) (flux : ⇑F =ᵐ[ℒ] fun x => A x (u.val.2 x))
    (weak : ∀ t : zeroDirichletGraph D, inner ℝ F t.val.2 = 0)
    (z : E) {t : ℝ} (ht : t ≠ 0) {η : E → ℝ} (hs : ContDiff ℝ ∞ η)
    {B N : ℝ} (B0 : 0 ≤ B) (N0 : 0 ≤ N)
    (Bη : ∀ x, ‖η x‖ ≤ B) (Nη : ∀ x, ‖gradient η x‖ ≤ N)
    (sub0 : G ∩ tsupport (η^2) ⊆ S)
    (sub1 : ((fun x => x+t•z) ⁻¹' G) ∩ tsupport (η^2) ⊆ S)
    (h0 : S ⊆ D) (h1 : (fun x => x-t•z) ⁻¹' S ⊆ D)
    {ell M K : ℝ} (hell : 0 < ell) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (elliptic : ∀ x w, ell*‖w‖^2 ≤ inner ℝ (A x w) w)
    (ab : ∀ x, ‖A x‖ ≤ M)
    (kb : ∀ x, ‖graphDQCoeff A (t•z) t⁻¹ x‖ ≤ K) :
    ell/2*(∫ x, (η x)^2*‖graphDQGrad u (t•z) t⁻¹ x‖^2 ∂ℒ) ≤
      (4*M^2/ell+1)*(N^2*(‖z‖ * ‖u.val.2‖)^2) +
        (K^2/ell+K^2)*(B^2*‖u.val.2‖^2) := by
  let v := graphDQGrad u (t•z) t⁻¹
  let w := graphDQValue u (t•z) t⁻¹
  have ηg : Continuous (gradient η) := (InnerProductSpace.toDual ℝ E).symm.continuous.comp
    (hs.continuous_fderiv (by simp))
  have Bi (x : E) : ‖(η^2) x‖ ≤ B^2 := by
    rw [Pi.pow_apply,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (Bη x) 2
  have Ni (x : E) : ‖gradient (η^2) x‖ ≤ 2*B*N := by
    rw [gradient_sq_cutoff hs,norm_smul,norm_mul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    calc
      _ ≤ (2*B)*‖gradient η x‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Bη x) (by norm_num)) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nη x) (by positivity)
  have aI := (weighted_sq_integrable_bound (graphDQGrad_memLp u (t•z) t⁻¹)
    hs.continuous.aestronglyMeasurable B0 (Eventually.of_forall Bη)).1
  obtain ⟨bI,hb⟩ := weighted_sq_integrable_bound (graphDQValue_memLp u (t•z) t⁻¹)
      ηg.norm.aestronglyMeasurable N0 (Eventually.of_forall fun x => by simpa using Nη x)
  obtain ⟨cI,hc⟩ := weighted_sq_integrable_bound (Lp.memLp u.val.2)
    hs.continuous.aestronglyMeasurable B0 (Eventually.of_forall Bη)
  have Bconv (x : E) : ‖gradient η x‖^2*‖w x‖^2 = (w x)^2*‖gradient η x‖^2 := by
    rw [Real.norm_eq_abs,sq_abs,mul_comm]
  change Integrable (fun x => ‖gradient η x‖^2*‖w x‖^2) ℒ at bI
  change (∫ x, ‖gradient η x‖^2*‖w x‖^2 ∂ℒ) ≤ N^2*(∫ x, ‖w x‖^2 ∂ℒ) at hb
  simp_rw [Bconv] at bI hb
  simp_rw [Real.norm_eq_abs,sq_abs] at hb
  have bndB := hb.trans (mul_le_mul_of_nonneg_left (graphDQValue_integral_sq u z ht) (sq_nonneg N))
  have ec : ‖u.val.2‖^2 = ∫ x, ‖u.val.2 x‖^2 ∂ℒ := by
    simpa only [Lp.toLp_coeFn] using vector_norm_sq_eq_integral (Lp.memLp u.val.2)
  rw [← ec] at hc
  refine (localized_dirichlet_DQ_energy u F A flux weak (t•z) t⁻¹ hs Bi Ni sub0 sub1 h0 h1
    hell hM hK (Eventually.of_forall fun x => elliptic (x+t•z) (v x))
    (Eventually.of_forall fun x => ((A (x+t•z)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (ab _) (norm_nonneg _)))
    (Eventually.of_forall fun x => ((graphDQCoeff A (t•z) t⁻¹ x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (kb _) (norm_nonneg _))) aI bI cI).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left bndB (by positivity))
    (mul_le_mul_of_nonneg_left hc (by positivity))

#print axioms graphDQValue_integral_sq
#print axioms uniform_dirichlet_DQ_energy
end
end WassersteinHarmonicMapUniqueness
