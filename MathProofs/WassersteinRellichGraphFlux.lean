import MathProofs.WassersteinRellichFlatIntegration
import MathProofs.WassersteinRellichField

/-! The divergence theorem over a smooth graph epigraph for a compact
smooth vector field. The normal is deliberately unnormalized: the
horizontal integral is the exact projected flux, before converting it
to Hausdorff surface measure. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure InnerProductSpace ContinuousLinearMap
open scoped ContDiff Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "P" => X × ℝ
local notation "ℒ" => (volume : Measure ℝ)
local notation "ν" => (Measure.prod (volume : Measure X) ℒ)
local notation "e" => EuclideanSpace.basisFun (Fin d) ℝ

def productFluxDivergence (F : P → P) (z : P) : ℝ :=
  (∑ i : Fin d, fderiv ℝ (fun w ↦ inner ℝ (F w).1 (e i)) z (e i,0)) +
    fderiv ℝ (fun w ↦ (F w).2) z (0,1)

set_option maxHeartbeats 850000 in
theorem flat_halfspace_product_flux_integral (F : P → P)
    (fs : ContDiff ℝ 1 F) (fc : HasCompactSupport F) :
    (∫ z in (univ : Set X) ×ˢ Ioi (0:ℝ), productFluxDivergence F z ∂ν) =
      -(∫ x : X, (F (x,0)).2) := by
  let f (i : Fin d) (z : P) := inner ℝ (F z).1 (e i)
  let g (z : P) := (F z).2
  have fS (i : Fin d) : ContDiff ℝ 1 (f i) :=
    (fs.fst).inner ℝ contDiff_const
  have gS : ContDiff ℝ 1 g := fs.snd
  have fC (i : Fin d) : HasCompactSupport (f i) :=
    fc.comp_left (g:=fun x : P ↦ inner ℝ x.1 (e i)) (by simp)
  have gC : HasCompactSupport g := fc.comp_left (g:=Prod.snd) rfl
  have fI (i : Fin d) : Integrable (fun z ↦ fderiv ℝ (f i) z (e i,0)) ν :=
    (((fS i).continuous_fderiv le_rfl).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((fC i).fderiv_apply ℝ _)
  have gI : Integrable (fun z ↦ fderiv ℝ g z (0,1)) ν :=
    ((gS.continuous_fderiv le_rfl).clm_apply continuous_const).integrable_of_hasCompactSupport
      (gC.fderiv_apply ℝ _)
  change (∫ z in (univ : Set X) ×ˢ Ioi (0:ℝ),
      (∑ i : Fin d, fderiv ℝ (f i) z (e i,0))+fderiv ℝ g z (0,1) ∂ν) = _
  rw [integral_add (integrable_finset_sum _ (fun i _ ↦ (fI i).integrableOn)) gI.integrableOn,
    integral_finset_sum _ (fun i _ ↦ (fI i).integrableOn)]
  have z (i : Fin d) : (∫ w in (univ : Set X) ×ˢ Ioi (0:ℝ), fderiv ℝ (f i) w (e i,0) ∂ν) = 0 :=
    flat_halfspace_horizontal_derivative_integral_zero volume (fS i) (fC i) _
  simp_rw [z,Finset.sum_const_zero,zero_add]
  exact flat_halfspace_vertical_derivative_integral volume gS gC

def smoothGraphShear (g : X → ℝ) (gc : Continuous g) : P ≃ₜ P where
  toFun z := (z.1,z.2+g z.1)
  invFun z := (z.1,z.2-g z.1)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  continuous_toFun := continuous_fst.prodMk (continuous_snd.add (gc.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (gc.comp continuous_fst))

def graphShearFlux (g : X → ℝ) (F : P → P) (z : P) : P :=
  let w := F (z.1,z.2+g z.1)
  (w.1,w.2-fderiv ℝ g z.1 w.1)

theorem graphShearFlux_smooth {g : X → ℝ} {F : P → P}
    (gs : ContDiff ℝ 2 g) (fs : ContDiff ℝ 1 F) : ContDiff ℝ 1 (graphShearFlux g F) := by
  let T (z : P) := (z.1,z.2+g z.1)
  let H := F ∘ T
  have ts : ContDiff ℝ 1 T :=
    contDiff_fst.prodMk (contDiff_snd.add ((gs.of_le (by norm_num)).comp contDiff_fst))
  have hs : ContDiff ℝ 1 H := fs.comp ts
  have ds : ContDiff ℝ 1 (fun z : P ↦ fderiv ℝ g z.1) :=
    (gs.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).comp contDiff_fst
  exact hs.fst.prodMk (hs.snd.sub (ds.clm_apply hs.fst))

theorem graphShearFlux_compact {g : X → ℝ} {F : P → P}
    (gc : Continuous g) (fc : HasCompactSupport F) : HasCompactSupport (graphShearFlux g F) := by
  let H := F ∘ smoothGraphShear g gc
  have hc : HasCompactSupport H := fc.comp_homeomorph _
  apply hc.isCompact.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra h
  have hz0 : H z = 0 := image_eq_zero_of_notMem_tsupport h
  apply hz
  change ((H z).1,(H z).2-fderiv ℝ g z.1 (H z).1) = 0
  simp [hz0]

theorem graphShear_derivative_apply {g : X → ℝ} {z : P} (gd : DifferentiableAt ℝ g z.1) (w : P) :
    fderiv ℝ (fun z : P ↦ (z.1,z.2+g z.1)) z w =
      (w.1,w.2+fderiv ℝ g z.1 w.1) := by
  let f : P →L[ℝ] X := ContinuousLinearMap.fst ℝ X ℝ
  let s : P →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ X ℝ
  let L : P →L[ℝ] P := f.prod (s+(fderiv ℝ g z.1).comp f)
  have h : HasFDerivAt (fun z : P ↦ (z.1,z.2+g z.1)) L z :=
    f.hasFDerivAt.prodMk (s.hasFDerivAt.add (gd.hasFDerivAt.comp z f.hasFDerivAt))
  rw [h.fderiv]
  rfl

set_option maxHeartbeats 1700000 in
theorem graphShearFlux_divergence {g : X → ℝ} {F : P → P}
    (gs : ContDiff ℝ 2 g) (fs : ContDiff ℝ 1 F) (z : P) :
    productFluxDivergence (graphShearFlux g F) z =
      productFluxDivergence F (z.1,z.2+g z.1) := by
  let T (w : P) := (w.1,w.2+g w.1)
  let H := F ∘ T
  let A := fderiv ℝ F (T z)
  let B := fderiv ℝ g z.1
  let h := graphShearFlux g F
  have gd : DifferentiableAt ℝ g z.1 := gs.differentiable (by norm_num) z.1
  have td : DifferentiableAt ℝ T z :=
    (differentiableAt_fst.prodMk (differentiableAt_snd.add (gd.comp z differentiableAt_fst)))
  have fd : DifferentiableAt ℝ F (T z) := fs.differentiable le_rfl _
  have hd : DifferentiableAt ℝ H z := fd.comp z td
  have Hd (w : P) : fderiv ℝ H z w = A (w.1,w.2+B w.1) := by
    rw [fderiv_comp z fd td,ContinuousLinearMap.comp_apply,graphShear_derivative_apply gd]
  have hd0 : fderiv ℝ H z (0,1) = A (0,1) := by rw [Hd]; simp
  have hf (i : Fin d) :
      fderiv ℝ (fun w ↦ inner ℝ (h w).1 (e i)) z (e i,0) =
        fderiv ℝ (fun w ↦ inner ℝ (F w).1 (e i)) (T z) (e i,0) +
          B (e i)*inner ℝ (A (0,1)).1 (e i) := by
    let J : P →L[ℝ] ℝ := (innerSL ℝ (e i)).comp (ContinuousLinearMap.fst ℝ X ℝ)
    have jf (q : P) : J q = inner ℝ q.1 (e i) := by
      change inner ℝ (e i) q.1 = _
      exact real_inner_comm _ _
    change fderiv ℝ (fun w ↦ inner ℝ (H w).1 (e i)) z (e i,0) = _
    simp_rw [← jf]
    change fderiv ℝ (J ∘ H) z (e i,0) = fderiv ℝ (J ∘ F) (T z) (e i,0)+_
    have HH : fderiv ℝ (J ∘ H) z (e i,0) = J (A (e i,B (e i))) := by
      rw [(J.hasFDerivAt.comp z hd.hasFDerivAt).fderiv]
      change J (fderiv ℝ H z (e i,0)) = _
      rw [Hd]
      simp
    have FF : fderiv ℝ (J ∘ F) (T z) (e i,0) = J (A (e i,0)) := by
      rw [(J.hasFDerivAt.comp (T z) fd.hasFDerivAt).fderiv]
      rfl
    rw [HH,FF]
    have eq : (e i,B (e i)) = (e i,0)+(B (e i)) • ((0,1):P) := by ext <;> simp
    rw [eq,map_add,map_smul,map_add,map_smul,smul_eq_mul]
  have hv : fderiv ℝ (fun w ↦ (h w).2) z (0,1) =
      fderiv ℝ (fun w ↦ (F w).2) (T z) (0,1) - B (A (0,1)).1 := by
    have hs := graphShearFlux_smooth gs fs
    have zs : DifferentiableAt ℝ (fun w ↦ (h w).2) z := hs.snd.differentiable le_rfl _
    have hsnd : DifferentiableAt ℝ (fun w ↦ (H w).2) z := hd.snd
    have hb1 : DifferentiableAt ℝ (fun w ↦ B (H w).1) z := B.differentiableAt.comp z hd.fst
    have E0 : (fun t : ℝ ↦ (h (z.1,t)).2) =
        (fun t : ℝ ↦ (H (z.1,t)).2-B (H (z.1,t)).1) := rfl
    let Tt (t : ℝ) : P := (z.1,t)
    have dt : DifferentiableAt ℝ Tt z.2 := differentiableAt_const z.1 |>.prodMk differentiableAt_id
    have t1 : DifferentiableAt ℝ (fun t : ℝ ↦ (H (z.1,t)).2) z.2 := by
      change DifferentiableAt ℝ ((fun w : P ↦ (H w).2) ∘ Tt) z.2
      exact hsnd.comp z.2 dt
    have t2 : DifferentiableAt ℝ (fun t : ℝ ↦ B (H (z.1,t)).1) z.2 := by
      change DifferentiableAt ℝ ((fun w : P ↦ B (H w).1) ∘ Tt) z.2
      exact hb1.comp z.2 dt
    rw [← deriv_prod_section_right zs,E0]
    change deriv ((fun t : ℝ ↦ (H (z.1,t)).2) - (fun t : ℝ ↦ B (H (z.1,t)).1)) z.2 = _
    rw [deriv_sub t1 t2,deriv_prod_section_right hsnd,deriv_prod_section_right hb1]
    let J : P →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ X ℝ
    let K : P →L[ℝ] ℝ := B.comp (ContinuousLinearMap.fst ℝ X ℝ)
    change fderiv ℝ (J ∘ H) z (0,1) - fderiv ℝ (K ∘ H) z (0,1) =
      fderiv ℝ (J ∘ F) (T z) (0,1) - _
    rw [(J.hasFDerivAt.comp z hd.hasFDerivAt).fderiv,
      (K.hasFDerivAt.comp z hd.hasFDerivAt).fderiv,(J.hasFDerivAt.comp (T z) fd.hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.comp_apply,hd0]
    rfl
  unfold productFluxDivergence
  change (∑ i : Fin d, fderiv ℝ (fun w ↦ inner ℝ (h w).1 (e i)) z (e i,0)) +
    fderiv ℝ (fun w ↦ (h w).2) z (0,1) = _
  simp_rw [hf,hv,Finset.sum_add_distrib]
  have eq : (∑ i : Fin d, B (e i)*inner ℝ (A (0,1)).1 (e i)) = B (A (0,1)).1 := by
    calc
      _ = ∑ i : Fin d, B (inner ℝ (A (0,1)).1 (e i) • e i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul,smul_eq_mul,mul_comm]
      _ = _ := by rw [← _root_.map_sum,source_basis_sum_real_inner]
  rw [eq]
  ring

set_option maxHeartbeats 1300000 in
theorem smooth_epigraph_divergence_projected_flux {g : X → ℝ} {F : P → P}
    (gs : ContDiff ℝ 2 g) (fs : ContDiff ℝ 1 F) (fc : HasCompactSupport F) :
    (∫ z in {z : P | g z.1 < z.2}, productFluxDivergence F z ∂ν) =
      ∫ x : X, fderiv ℝ g x (F (x,g x)).1 - (F (x,g x)).2 := by
  let T := smoothGraphShear g gs.continuous
  let S : Set P := {z : P | g z.1 < z.2}
  have ms : MeasurableSet S := (isOpen_lt (gs.continuous.comp continuous_fst) continuous_snd).measurableSet
  have msT : MeasurePreserving T ν ν := graphShear_measurePreserving volume gs.continuous.measurable
  have pre : T ⁻¹' S = (univ : Set X) ×ˢ Ioi (0:ℝ) := by
    ext z
    change (g z.1 < z.2+g z.1) ↔ (z.1 ∈ (univ : Set X) ∧ 0 < z.2)
    simp
  have changeV := msT.setIntegral_preimage_emb T.isClosedEmbedding.measurableEmbedding
    (productFluxDivergence F) S
  rw [pre] at changeV
  change (∫ z in S, productFluxDivergence F z ∂ν) = _
  rw [← changeV]
  have eq (z : P) : productFluxDivergence F (T z) =
      productFluxDivergence (graphShearFlux g F) z := (graphShearFlux_divergence gs fs z).symm
  simp_rw [eq]
  rw [flat_halfspace_product_flux_integral _ (graphShearFlux_smooth gs fs) (graphShearFlux_compact gs.continuous fc),
    ← integral_neg]
  apply integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change -((F (x,0+g x)).2-fderiv ℝ g x (F (x,0+g x)).1) = _
  rw [zero_add,neg_sub]

#print axioms graphShearFlux_divergence
#print axioms smooth_epigraph_divergence_projected_flux
end
end WassersteinHarmonicMapUniqueness
