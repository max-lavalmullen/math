import MathProofs.WassersteinBoundaryMaximum

/-! The weak harmonic extension is ordered by the actual boundary data,
independently of exterior and interior choices of smooth extensions. -/
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "A" => (zeroDirichletGraph (univ : Set E))

theorem smoothAmbientGraph_add {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hcg : HasCompactSupport g) :
    smoothAmbientGraph (hf.add hg) (hcf.add hcg) = smoothAmbientGraph hf hcf + smoothAmbientGraph hg hcg := by
  apply Subtype.ext
  change smoothGraphPair (hf.add hg) (hcf.add hcg) = smoothGraphPair hf hcf + smoothGraphPair hg hcg
  have e (x : E) : gradient (f+g) x = (gradient f + gradient g) x := by
    unfold gradient
    rw [fderiv_add ((hf.differentiable (by simp)) x) ((hg.differentiable (by simp)) x)]
    simp
  apply Prod.ext
  · exact (smooth_test_l2 hf hcf).toLp_add (smooth_test_l2 hg hcg)
  · simp only [smoothGraphPair, Prod.snd_add]
    rw [← (smooth_gradient_l2 hf hcf).toLp_add (smooth_gradient_l2 hg hcg)]
    exact (smooth_gradient_l2 (hf.add hg) (hcf.add hcg)).toLp_congr
      ((smooth_gradient_l2 hf hcf).add (smooth_gradient_l2 hg hcg)) (Eventually.of_forall e)

theorem smoothAmbientGraph_smul (t : ℝ) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f) :
    smoothAmbientGraph (hf.const_smul t) (hcf.smul_left (f := fun _ ↦ t)) = t • smoothAmbientGraph hf hcf := by
  apply Subtype.ext
  change smoothGraphPair (hf.const_smul t) (hcf.smul_left (f := fun _ ↦ t)) =
    t • smoothGraphPair hf hcf
  have e (x : E) : gradient (t • f) x = (t • gradient f) x := by
    unfold gradient
    rw [fderiv_const_smul ((hf.differentiable (by simp)) x)]
    simp
  apply Prod.ext
  · exact (smooth_test_l2 hf hcf).toLp_const_smul t
  · change (smooth_gradient_l2 (hf.const_smul t) (hcf.smul_left (f := fun _ ↦ t))).toLp
      (gradient (t • f)) = t • (smooth_gradient_l2 hf hcf).toLp (gradient f)
    rw [← (smooth_gradient_l2 hf hcf).toLp_const_smul t]
    exact (smooth_gradient_l2 (hf.const_smul t) (hcf.smul_left (f := fun _ ↦ t))).toLp_congr
      ((smooth_gradient_l2 hf hcf).const_smul t) (Eventually.of_forall e)

theorem ambient_harmonic_correction_add {Ω : Set E} {u w : A} {c k : zeroDirichletGraph Ω}
    (hc : AmbientHarmonicCorrection u c) (hk : AmbientHarmonicCorrection w k) :
    AmbientHarmonicCorrection (u+w) (c+k) := by
  intro b
  change inner ℝ ((u.val.2+w.val.2)+(c.val.2+k.val.2)) b.val.2 = 0
  rw [show (u.val.2+w.val.2)+(c.val.2+k.val.2) =
      (u.val.2+c.val.2)+(w.val.2+k.val.2) by abel, inner_add_left, hc b, hk b, add_zero]

theorem ambient_harmonic_correction_smul {Ω : Set E} {u : A} {c : zeroDirichletGraph Ω}
    (hc : AmbientHarmonicCorrection u c) (t : ℝ) :
    AmbientHarmonicCorrection (t • u) (t • c) := by
  intro b
  change inner ℝ (t • u.val.2 + t • c.val.2) b.val.2 = 0
  rw [← smul_add, real_inner_smul_left, hc b, mul_zero]

theorem corrected_lift_add_scalar_ae {Ω : Set E} (u w : A) (c k : zeroDirichletGraph Ω) :
    (⇑(ambientCorrectedLift (u+w) (c+k)).val.1) =ᵐ[ℒ]
      (fun x ↦ (ambientCorrectedLift u c).val.1 x + (ambientCorrectedLift w k).val.1 x) := by
  have e : (ambientCorrectedLift (u+w) (c+k)).val.1 =
      (ambientCorrectedLift u c).val.1 + (ambientCorrectedLift w k).val.1 := by
    change (u.val.1+w.val.1)+(c.val.1+k.val.1) = (u.val.1+c.val.1)+(w.val.1+k.val.1)
    abel
  rw [e]
  exact Lp.coeFn_add _ _

theorem corrected_lift_smul_scalar_ae {Ω : Set E} (u : A) (c : zeroDirichletGraph Ω) (t : ℝ) :
    (⇑(ambientCorrectedLift (t • u) (t • c)).val.1) =ᵐ[ℒ]
      (fun x ↦ t * (ambientCorrectedLift u c).val.1 x) := by
  rw [show (ambientCorrectedLift (t • u) (t • c)).val.1 =
      t • (ambientCorrectedLift u c).val.1 from (smul_add _ _ _).symm]
  exact Lp.coeFn_smul t _

theorem ambient_harmonic_boundary_lower {Ω : Set E} (oΩ : IsOpen Ω)
    {R m : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ Metric.closedBall 0 R) (hd : 0 < d)
    {f : E → ℝ} (fs : ContDiff ℝ ∞ f) (fc : HasCompactSupport f)
    (bd : ∀ x ∈ frontier Ω, m ≤ f x)
    {c : zeroDirichletGraph Ω} (cc : AmbientHarmonicCorrection (smoothAmbientGraph fs fc) c)
    {v : E → ℝ} (vh : HarmonicOnNhd v Ω)
    (ve : v =ᵐ[(ℒ).restrict Ω] (⇑(ambientCorrectedLift (smoothAmbientGraph fs fc) c).val.1)) :
    ∀ x ∈ Ω, m ≤ v x := by
  let t : ℝ := -1
  have fs' := fs.const_smul t
  have fc' := fc.smul_left (f := fun _ ↦ t)
  have ecc := smoothAmbientGraph_smul t fs fc
  have cc' : AmbientHarmonicCorrection (smoothAmbientGraph fs' fc') (t • c) := by
    rw [ecc]; exact ambient_harmonic_correction_smul cc t
  have hbound : ∀ x ∈ frontier Ω, (t • f) x ≤ -m := by
    intro x hx
    simpa [t] using neg_le_neg (bd x hx)
  have vv : (t • v) =ᵐ[(ℒ).restrict Ω]
      (⇑(ambientCorrectedLift (smoothAmbientGraph fs' fc') (t • c)).val.1) := by
    rw [ecc]
    have eq := ae_mono (Measure.restrict_le_self (s := Ω))
      (corrected_lift_smul_scalar_ae (smoothAmbientGraph fs fc) c t)
    filter_upwards [ve,eq] with x h j
    change t * v x = _
    rw [h,j]
  intro x hx
  have H := ambient_harmonic_boundary_upper oΩ hR sub hd fs' fc' hbound cc' (vh.const_smul (c := t)) vv x hx
  simpa [t] using H

#print axioms smoothAmbientGraph_add
#print axioms smoothAmbientGraph_smul
#print axioms ambient_harmonic_correction_add
#print axioms ambient_harmonic_correction_smul
#print axioms corrected_lift_add_scalar_ae
#print axioms corrected_lift_smul_scalar_ae
#print axioms ambient_harmonic_boundary_lower
end
end WassersteinHarmonicMapUniqueness
