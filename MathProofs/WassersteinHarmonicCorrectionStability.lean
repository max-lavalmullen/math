import MathProofs.WassersteinEuclideanWeakPoisson

/-! Strong convergence of ambient lifts implies strong convergence of
their weak harmonic extensions. This orthogonal-projection argument
does not identify the harmonic extension with a boundary kernel. -/
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "U" => (Lp ℝ 2 ℒ)
local notation "V" => (Lp E 2 ℒ)

theorem euclidean_harmonic_correction_stability {Ω : Set E} {R : ℝ} (hR : 0 ≤ R)
    (hΩ : Ω ⊆ Metric.closedBall 0 R) (hd : 0 < d) (G H : V)
    (a c : zeroDirichletGraph Ω)
    (ha : ∀ b : zeroDirichletGraph Ω, inner ℝ (G+a.val.2) b.val.2 = 0)
    (hc : ∀ b : zeroDirichletGraph Ω, inner ℝ (H+c.val.2) b.val.2 = 0) :
    ‖(G+a.val.2)-(H+c.val.2)‖^2 + ‖a.val.2-c.val.2‖^2 = ‖G-H‖^2 ∧
    ‖a.val-c.val‖ ≤ (2*R+1)*‖G-H‖ := by
  let D := (G+a.val.2)-(H+c.val.2)
  let V₀ := a.val.2-c.val.2
  have O : inner ℝ D (-V₀) = 0 := by
    have A := ha (a-c)
    have C := hc (a-c)
    change inner ℝ (G+a.val.2) V₀ = 0 at A
    change inner ℝ (H+c.val.2) V₀ = 0 at C
    rw [inner_neg_right]; dsimp only [D]; rw [inner_sub_left,A,C,sub_self,neg_zero]
  have Q : ‖G-H‖^2 = ‖D‖^2+‖V₀‖^2 := by
    have eq : G-H = D + -V₀ := by dsimp [D,V₀]; abel
    nth_rw 1 [eq]
    simpa only [norm_neg,pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero D (-V₀) O
  refine ⟨Q.symm,?_⟩
  have A : ‖V₀‖ ≤ ‖G-H‖ := by
    by_contra! h
    have l := pow_lt_pow_left₀ h (norm_nonneg (G-H)) (by decide : (2:ℕ) ≠ 0)
    linarith only [l,Q,sq_nonneg ‖D‖]
  have B := zeroDirichletGraph_poincare hR hΩ hd (a-c)
  change ‖a.val.1-c.val.1‖ ≤ (2*R+1)*‖V₀‖ at B
  change max ‖a.val.1-c.val.1‖ ‖V₀‖ ≤ _
  exact max_le (B.trans (mul_le_mul_of_nonneg_left A (by positivity)))
    (A.trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith)))

theorem euclidean_harmonic_lift_tendsto {Ω : Set E} {R : ℝ} (hR : 0 ≤ R)
    (hΩ : Ω ⊆ Metric.closedBall 0 R) (hd : 0 < d)
    {I : Type*} {l : Filter I} {G : I → U × V} {H : U × V}
    (lim : Tendsto G l (𝓝 H))
    (a : I → zeroDirichletGraph Ω) (c : zeroDirichletGraph Ω)
    (ha : ∀ i (b : zeroDirichletGraph Ω), inner ℝ ((G i).2+(a i).val.2) (b : U×V).2 = 0)
    (hc : ∀ b : zeroDirichletGraph Ω, inner ℝ (H.2+c.val.2) b.val.2 = 0) :
    Tendsto (fun i ↦ G i+(a i).val) l (𝓝 (H+c.val)) := by
  have Vlim : Tendsto (fun i ↦ (G i).2) l (𝓝 H.2) :=
    continuous_snd.continuousAt.tendsto.comp lim
  have Glim := tendsto_iff_dist_tendsto_zero.mp Vlim
  have B : Tendsto (fun i ↦ (2*R+1)*dist (G i).2 H.2) l (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := 2*R+1)).mul Glim
  have A : Tendsto (fun i ↦ (a i).val) l (𝓝 c.val) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds B
      (fun _ ↦ dist_nonneg)
    intro i
    simpa only [dist_eq_norm] using
      (euclidean_harmonic_correction_stability hR hΩ hd _ _ (a i) c (ha i) hc).2
  exact lim.add A

#print axioms euclidean_harmonic_correction_stability
#print axioms euclidean_harmonic_lift_tendsto
end
end WassersteinHarmonicMapUniqueness
