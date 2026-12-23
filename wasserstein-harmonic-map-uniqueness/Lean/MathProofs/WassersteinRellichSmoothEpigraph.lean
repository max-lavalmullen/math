import MathProofs.WassersteinRellichEuclideanSplit

/-! Exact local Rellich estimate on a smooth graph epigraph, in
projected graph coordinates. Both the divergence calculation and the
boundary cancellation are intrinsic statements about the same smooth
field. No Lipschitz approximation or harmonic-measure density result
is asserted here. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure InnerProductSpace ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)
local notation "P" => X × ℝ
local notation "ℒ" => (volume : Measure E)
local notation "ν" => (Measure.prod (volume : Measure X) (volume : Measure ℝ))

def rellichSmoothEpigraph (i : Fin (d+1)) (g : X → ℝ) : Set E :=
  (rellichVerticalSplit i).symm ⁻¹' {z : P | g z.1 < z.2}

def rellichGraphPoint (i : Fin (d+1)) (g : X → ℝ) (x : X) : E :=
  rellichVerticalSplit i (x,g x)

def rellichGraphOutward (i : Fin (d+1)) (g : X → ℝ) (x : X) : E :=
  rellichVerticalSplit i (gradient g x,-1)

theorem rellichVerticalSplit_divergence_epigraph (i : Fin (d+1)) {g : X → ℝ} {F : E → E}
    (gs : ContDiff ℝ 2 g) (fs : ContDiff ℝ 1 F) (fc : HasCompactSupport F) :
    (∫ z in rellichSmoothEpigraph i g, sourceTraceDivergence F z ∂ℒ) =
      ∫ x : X, inner ℝ (F (rellichGraphPoint i g x)) (rellichGraphOutward i g x) := by
  let A := rellichVerticalSplit i
  let S : Set P := {z | g z.1 < z.2}
  let D : Set E := A.symm ⁻¹' S
  let Q (w : P) : P := A.symm (F (A w))
  have Qs : ContDiff ℝ 1 Q := A.symm.contDiff.comp (fs.comp A.contDiff)
  have Qc : HasCompactSupport Q := (fc.comp_homeomorph A.toHomeomorph).comp_left
    (g:=fun z ↦ A.symm z) (map_zero A.symm)
  have mp := rellichVerticalSplit_preserving i
  have Ae : MeasurableEmbedding A := A.toHomeomorph.isClosedEmbedding.measurableEmbedding
  have pre : A ⁻¹' D = S := by
    ext z
    change A.symm (A z) ∈ S ↔ z ∈ S
    rw [A.symm_apply_apply]
  have changeV := mp.setIntegral_preimage_emb Ae (sourceTraceDivergence F) D
  rw [pre] at changeV
  change (∫ z in D, sourceTraceDivergence F z ∂ℒ) = _
  rw [← changeV]
  have eq (z : P) : sourceTraceDivergence F (A z) = productFluxDivergence Q z :=
    (rellichVerticalSplit_divergence_transport i (fs.differentiable le_rfl _)).symm
  change (∫ z in S, sourceTraceDivergence F (A z) ∂ν) = _
  simp_rw [eq]
  exact (smooth_epigraph_divergence_projected_flux gs Qs Qc).trans (integral_congr_ae
    (ae_of_all _ fun x ↦ by
      have I := rellichVerticalSplit_inner i (Q (x,g x)) (gradient g x,-1)
      change inner ℝ (A (Q (x,g x))) (A (gradient g x,-1)) =
        inner ℝ (Q (x,g x)).1 (gradient g x)+(Q (x,g x)).2*(-1) at I
      rw [show A (Q (x,g x)) = F (A (x,g x)) from A.apply_symm_apply _,
        real_inner_comm (gradient g x) (Q (x,g x)).1] at I
      rw [gradient_inner_eq_fderiv] at I
      change fderiv ℝ g x (Q (x,g x)).1 - (Q (x,g x)).2 =
        inner ℝ (F (A (x,g x))) (A (gradient g x,-1))
      rw [I]
      ring))

set_option maxHeartbeats 1150000 in
theorem rellichGraph_gradient_is_normal (i : Fin (d+1)) {g : X → ℝ} {u : E → ℝ}
    (x : X) (gd : DifferentiableAt ℝ g x)
    (ud : DifferentiableAt ℝ u (rellichGraphPoint i g x))
    (vanish : ∀ y : X, u (rellichGraphPoint i g y) = 0) :
    ∃ a : ℝ, gradient u (rellichGraphPoint i g x) = a • rellichGraphOutward i g x := by
  let A := rellichVerticalSplit i
  let q := rellichGraphPoint i g x
  let w := A.symm (gradient u q)
  let T (v : X) := A (v,g v)
  have Td := A.toContinuousLinearMap.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜:=ℝ) x).prodMk gd.hasFDerivAt)
  have h := (ud.hasFDerivAt.comp x Td).fderiv
  have eq : u ∘ T = fun _ : X ↦ (0:ℝ) := funext vanish
  change fderiv ℝ (u ∘ T) x = _ at h
  rw [eq,fderiv_const_apply] at h
  have tangent (v : X) : inner ℝ (gradient u q) (A (v,fderiv ℝ g x v)) = 0 := by
    have J := congrArg (fun B : X →L[ℝ] ℝ ↦ B v) h
    change 0 = fderiv ℝ u q (A (v,fderiv ℝ g x v)) at J
    rw [gradient_inner_eq_fderiv]
    exact J.symm
  have wh (v : X) : inner ℝ w.1 v = -(w.2*fderiv ℝ g x v) := by
    have I := rellichVerticalSplit_inner i w (v,fderiv ℝ g x v)
    change inner ℝ (A w) (A (v,fderiv ℝ g x v)) =
      inner ℝ w.1 v+w.2*fderiv ℝ g x v at I
    rw [show A w = gradient u q from A.apply_symm_apply _,tangent] at I
    linarith
  have w1 : w.1 = (-w.2) • gradient g x := by
    apply ext_inner_right ℝ
    intro v
    rw [wh,real_inner_smul_left,gradient_inner_eq_fderiv]
    ring
  refine ⟨-w.2,?_⟩
  change gradient u q = (-w.2) • A (gradient g x,-1)
  rw [← map_smul]
  have E0 : w = (-w.2) • ((gradient g x,-1):P) := by
    apply Prod.ext
    · exact w1
    · change w.2 = -w.2 * -1
      ring
  exact (A.apply_symm_apply _).symm.trans (congrArg A E0)

theorem sourceRellichField_unnormalized_boundary_normal (u : E → ℝ) (b x n : E) (a : ℝ)
    (hG : gradient u x = a • n) :
    inner ℝ (sourceRellichField u b x) n =
      -‖gradient u x‖^2*inner ℝ b n := by
  unfold sourceRellichField
  rw [hG,norm_smul,Real.norm_eq_abs]
  simp only [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  rw [real_inner_comm n b, mul_pow,sq_abs]
  ring

set_option maxHeartbeats 1900000 in
theorem rellich_smooth_epigraph_gradient_square_estimate (i : Fin (d+1))
    {g : X → ℝ} {u φ : E → ℝ} (gs : ContDiff ℝ 2 g) (us : ContDiff ℝ 2 u)
    (ps : ContDiff ℝ 1 φ) (pc : HasCompactSupport φ)
    (zero_graph : ∀ y : X, u (rellichGraphPoint i g y) = 0)
    (harm : ∀ z ∈ rellichSmoothEpigraph i g ∩ tsupport φ, Δ u z = 0) :
    (∫ x : X, φ (rellichGraphPoint i g x)*‖gradient u (rellichGraphPoint i g x)‖^2) ≤
      ∫ z in rellichSmoothEpigraph i g, 3*‖fderiv ℝ φ z‖*‖gradient u z‖^2 ∂ℒ := by
  let A := rellichVerticalSplit i
  let b := A (0,1)
  let D := rellichSmoothEpigraph i g
  let F (z : E) := φ z • sourceRellichField u b z
  have gsG : ContDiff ℝ 1 (gradient u) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
      (us.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2))
  have Fs : ContDiff ℝ 1 F := by
    have e : sourceRellichField u b = fun z ↦
        inner ℝ (gradient u z) (gradient u z) • b -
          (2*inner ℝ (gradient u z) b) • gradient u z := by
      funext z
      simp [sourceRellichField,real_inner_self_eq_norm_sq]
    unfold F
    rw [e]
    apply ps.smul
    exact ((gsG.inner ℝ gsG).smul contDiff_const).sub
      ((contDiff_const.mul (gsG.inner ℝ contDiff_const)).smul gsG)
  have Fc : HasCompactSupport F := pc.smul_right
  have I := rellichVerticalSplit_divergence_epigraph i gs Fs Fc
  have vn (x : X) : inner ℝ b (rellichGraphOutward i g x) = -1 := by
    change inner ℝ (A (0,1)) (A (gradient g x,-1)) = _
    rw [rellichVerticalSplit_inner]
    simp
  have b1 : ‖b‖ = 1 := by
    have e := rellichVerticalSplit_inner i (0,1) (0,1)
    change inner ℝ b b = inner ℝ (0:X) 0 + (1:ℝ)*1 at e
    rw [real_inner_self_eq_norm_sq] at e
    simp only [inner_zero_left,one_mul,zero_add] at e
    nlinarith [norm_nonneg b]
  have boundary (x : X) : inner ℝ (F (rellichGraphPoint i g x)) (rellichGraphOutward i g x) =
      φ (rellichGraphPoint i g x)*‖gradient u (rellichGraphPoint i g x)‖^2 := by
    obtain ⟨a,H⟩ := rellichGraph_gradient_is_normal i x
      (gs.differentiable (by norm_num) x) (us.differentiable (by norm_num) _) zero_graph
    unfold F
    rw [real_inner_smul_left,sourceRellichField_unnormalized_boundary_normal u b _ _ a H,vn]
    ring
  simp_rw [boundary] at I
  rw [← I]
  have gnorm : Continuous (fun z : E ↦ ‖gradient u z‖^2) := gsG.continuous.norm.pow 2
  have pnorm : Continuous (fun z : E ↦ ‖fderiv ℝ φ z‖) := (ps.continuous_fderiv le_rfl).norm
  have pcN : HasCompactSupport (fun z : E ↦ ‖fderiv ℝ φ z‖) :=
    (pc.fderiv ℝ).comp_left (g:=norm) norm_zero
  have FcD : HasCompactSupport (sourceTraceDivergence F) := by
    apply Fc.isCompact.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    by_contra hn
    exact hz (by simp [sourceTraceDivergence,fderiv_of_notMem_tsupport ℝ hn])
  have IcD : Continuous (sourceTraceDivergence F) := by
    unfold sourceTraceDivergence
    apply continuous_finset_sum
    intro j _
    exact (((Fs.continuous_fderiv le_rfl).clm_apply continuous_const).inner continuous_const)
  have hI : Integrable (sourceTraceDivergence F) ℒ := IcD.integrable_of_hasCompactSupport FcD
  have rhsI : Integrable (fun z : E ↦ 3*‖fderiv ℝ φ z‖*‖gradient u z‖^2) ℒ :=
    ((continuous_const.mul pnorm).mul gnorm).integrable_of_hasCompactSupport
      ((pcN.mul_left).mul_right)
  have Dm : MeasurableSet D := ((isOpen_lt (gs.continuous.comp continuous_fst) continuous_snd).preimage
    A.symm.continuous).measurableSet
  apply integral_mono_ae hI.integrableOn rhsI.integrableOn
  filter_upwards [ae_restrict_mem Dm] with z hz
  have pD := ps.differentiable le_rfl z
  by_cases hφ : z ∈ tsupport φ
  · have H := sourceRellichField_cutoff_harmonic_bound (x:=z) (b:=b) us.contDiffAt (harm z ⟨hz,hφ⟩) pD
    exact (le_abs_self _).trans (by simpa only [F,b1,mul_one] using H)
  · have pz : φ z = 0 := image_eq_zero_of_notMem_tsupport hφ
    have dφ := fderiv_of_notMem_tsupport ℝ hφ
    have fr : DifferentiableAt ℝ (sourceRellichField u b) z := by
      have e : sourceRellichField u b = fun z ↦
        inner ℝ (gradient u z) (gradient u z) • b -
          (2*inner ℝ (gradient u z) b) • gradient u z := by
        funext z
        simp [sourceRellichField,real_inner_self_eq_norm_sq]
      rw [e]
      have gD := gsG.differentiable le_rfl z
      exact ((gD.inner ℝ gD).smul (differentiableAt_const b)).sub
        (((gD.inner ℝ (differentiableAt_const b)).const_mul 2).smul gD)
    change sourceTraceDivergence (fun q ↦ φ q • sourceRellichField u b q) z ≤ _
    rw [sourceTraceDivergence_smul pD fr,pz,dφ]
    simp

#print axioms rellichGraph_gradient_is_normal
#print axioms rellich_smooth_epigraph_gradient_square_estimate
end
end WassersteinHarmonicMapUniqueness
