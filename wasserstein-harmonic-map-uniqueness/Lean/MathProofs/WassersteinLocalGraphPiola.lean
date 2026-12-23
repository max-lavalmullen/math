import MathProofs.WassersteinRellichGraphFlux

/-! Pointwise Piola divergence for an interior differentiable field. -/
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

set_option maxHeartbeats 1700000 in
theorem graphShearFlux_divergence_at {g : X → ℝ} {F : P → P}
    (gs : ContDiff ℝ 2 g) (z : P) (fD : DifferentiableAt ℝ F (z.1,z.2+g z.1)) :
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
  have fd : DifferentiableAt ℝ F (T z) := fD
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
    have Bc : DifferentiableAt ℝ (fun w : P => fderiv ℝ g w.1) z :=
      ((gs.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).differentiable le_rfl z.1).comp z
        differentiableAt_fst
    have zs : DifferentiableAt ℝ (fun w ↦ (h w).2) z := hd.snd.sub (Bc.clm_apply hd.fst)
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


#print axioms graphShearFlux_divergence_at
end
end WassersteinHarmonicMapUniqueness
