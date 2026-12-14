import MathProofs.WassersteinActualRellichMomentLimit
import MathProofs.WassersteinProjectedGreenMomentLimit

/-! Strong scalar and gradient traces yield the actual Green field's
linear projected inward moment on a compact horizontal footprint. -/
open Set Filter Metric MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "P" => X × ℝ
local notation "E" => SourceEuclidean (d+1)
local notation "ℒX" => (volume : Measure X)
local notation "e" => EuclideanSpace.basisFun (Fin (d+1)) ℝ

theorem flat_test_flux_second_uniform_bound (i : Fin (d+1)) {g : X → ℝ}
    (gs : ContDiff ℝ 2 g) {f : E → ℝ} (fs : ContDiff ℝ ∞ f) (fc : HasCompactSupport f)
    {L : ℝ} (slope : ∀ x, ‖gradient g x‖ ≤ L) :
    Continuous (fun z : P => (flatPhysicalFlux i g (gradient f) z).2) ∧
    ∃ H : ℝ, ∀ z : P, ‖(flatPhysicalFlux i g (gradient f) z).2‖ ≤ H := by
  let A := rellichVerticalSplit i
  let T := flatChart i g gs.continuous
  let v (z : P) := A.symm (gradient f (T z))
  have gc := gradient_contDiff_supported fs fc
  obtain ⟨M,bM⟩ := gc.2.exists_bound_of_continuous gc.1
  have vc : Continuous v := A.symm.continuous.comp (gc.1.comp T.continuous)
  have qc : Continuous (fun z : P => gradient g z.1) := (sourceGradient_contDiff_one gs).continuous.comp continuous_fst
  have eq (z : P) := flatPhysicalFlux_second i gs.continuous (F := gradient f) z
  constructor
  · have e0 : (fun z : P => (flatPhysicalFlux i g (gradient f) z).2) =
        (fun z => (v z).2-inner ℝ (gradient g z.1) (v z).1) := funext eq
    rw [e0]
    exact vc.snd.sub (qc.inner vc.fst)
  · refine ⟨(1+L)*(‖(A.symm : E →L[ℝ] P)‖*M),fun z => ?_⟩
    rw [eq]
    change ‖(v z).2-inner ℝ (gradient g z.1) (v z).1‖ ≤ _
    have bV : ‖v z‖ ≤ ‖(A.symm : E →L[ℝ] P)‖*M :=
      (((A.symm : E →L[ℝ] P)).le_opNorm _).trans (mul_le_mul_of_nonneg_left (bM _) (norm_nonneg _))
    have p1 : ‖(v z).1‖ ≤ ‖v z‖ := le_max_left _ _
    have p2 : ‖(v z).2‖ ≤ ‖v z‖ := le_max_right _ _
    have p3 : ‖inner ℝ (gradient g z.1) (v z).1‖ ≤ L*(‖(A.symm : E →L[ℝ] P)‖*M) :=
      (norm_inner_le_norm (gradient g z.1) (v z).1).trans
        (mul_le_mul (slope z.1) (p1.trans bV) (norm_nonneg ((v z).1)) ((norm_nonneg (gradient g z.1)).trans (slope z.1)))
    exact ((norm_sub_le _ _).trans (add_le_add (p2.trans bV) p3)).trans_eq (by ring)

set_option maxHeartbeats 2400000 in
theorem actual_green_test_inward_moment (i : Fin (d+1)) {g : X → ℝ}
    (gs : ContDiff ℝ ∞ g) {u f : E → ℝ} (fs : ContDiff ℝ ∞ f) (fc : HasCompactSupport f)
    {B : Set X} (Bc : IsCompact B) {T : ℝ} (T0 : 0 < T)
    {L : ℝ} (L0 : 0 ≤ L) (slope : ∀ x, ‖gradient g x‖ ≤ L)
    (us : ∀ x ∈ B, ∀ t ∈ Ioo (0:ℝ) T, DifferentiableAt ℝ u (flatChart i g gs.continuous (x,t)))
    (out : ∀ x ∉ B, ∀ t ∈ Ioo (0:ℝ) T, flatChart i g gs.continuous (x,t) ∉ tsupport f)
    (S : ℝ → Lp ℝ 2 ((ℒX).restrict B)) (G : Fin (d+1) → ℝ → Lp ℝ 2 ((ℒX).restrict B))
    (G0 : Lp ℝ 2 ((ℒX).restrict B))
    (sr : ∀ t, t ∈ Ioo (0:ℝ) T → (⇑(S t)) =ᵐ[((ℒX).restrict B)]
      (fun x => u (flatChart i g gs.continuous (x,t))))
    (rep : ∀ j t, t ∈ Ioo (0:ℝ) T → (⇑(G j t)) =ᵐ[((ℒX).restrict B)]
      (fun x => inner ℝ (gradient (u ∘ euclideanGraphChart i g gs.continuous)
        (rellichVerticalSplit i (x,t))) (e j)))
    (ts : Tendsto S (𝓝[>] (0:ℝ)) (𝓝 0))
    (gt : ∀ j : Fin d, Tendsto (G (i.succAbove j)) (𝓝[>] (0:ℝ)) (𝓝 0))
    (gv : Tendsto (G i) (𝓝[>] (0:ℝ)) (𝓝 G0)) :
    Tendsto (fun t : ℝ => ∫ x : X, (flatPhysicalFlux i g (greenTestField u f) (x,t)).2)
      (𝓝[>] (0:ℝ)) (𝓝 (-(∫ x in B, f (flatChart i g gs.continuous (x,0))*
        (1+‖gradient g x‖^2)*G0 x))) := by
  let A := rellichVerticalSplit i
  let C := euclideanGraphChart i g gs.continuous
  let Pch := flatChart i g gs.continuous
  let F := flatPhysicalFlux i g (greenTestField u f)
  let ρ := (ℒX).restrict B
  let w (t : ℝ) (x : X) := f (Pch (x,t))
  let q (x : X) := 1+‖gradient g x‖^2
  let K (j : Fin d) (t : ℝ) (x : X) := w t x*(gradient g x) j
  let H (t : ℝ) (x : X) := (flatPhysicalFlux i g (gradient f) (x,t)).2
  have hB := Bc.isClosed.measurableSet
  haveI : IsFiniteMeasure ρ := ⟨by
    rw [show ρ = (ℒX).restrict B from rfl,Measure.restrict_apply_univ]; exact Bc.measure_lt_top⟩
  obtain ⟨M,δ,wb,wm,δ0,dif⟩ := inward_physical_cutoff_weight i gs.continuous
    (fs.of_le (by simp)) fc
  have hc := (sourceGradient_contDiff_one ((contDiff_infty.mp gs) 2)).continuous
  have qm : AEStronglyMeasurable q ρ := (continuous_const.add (hc.norm.pow 2)).aestronglyMeasurable
  have qb (x : X) : ‖q x‖ ≤ 1+L^2 := by
    rw [Real.norm_of_nonneg (by dsimp [q]; positivity)]
    exact add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) (slope x) 2) _
  obtain ⟨W,bW⟩ := fc.exists_bound_of_continuous fs.continuous
  have W0 : 0 ≤ W := (norm_nonneg _).trans (bW 0)
  have coord (j : Fin d) : Continuous (fun x => (gradient g x) j) := (continuous_apply j).comp hc
  have coef (j : Fin d) (x : X) : ‖(gradient g x) j‖ ≤ L := by
    have e1 := norm_inner_le_norm (𝕜 := ℝ) (gradient g x) (EuclideanSpace.basisFun (Fin d) ℝ j)
    rw [EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_right] at e1
    simpa only [EuclideanSpace.norm_single, norm_one, mul_one, one_mul, conj_trivial] using e1.trans (by simpa using slope x)
  obtain ⟨Hc,N,bN⟩ := flat_test_flux_second_uniform_bound i ((contDiff_infty.mp gs) 2) fs fc slope
  have J := projected_green_moment_limit gt ts gv ((wm 0).aestronglyMeasurable (μ:=ρ))
    wb (fun t => (wm t).aestronglyMeasurable) δ0 (Eventually.of_forall dif) qm
    (by positivity : 0 ≤ 1+L^2) qb (K:=K) (H:=H) (D:=W*L) (D':=N)
    (fun j => Eventually.of_forall fun t => ((wm t).mul (coord j).measurable).aestronglyMeasurable)
    (fun j => Eventually.of_forall fun t x => (norm_mul_le _ _).trans
      (mul_le_mul (bW _) (coef j x) (norm_nonneg _) W0))
    (Eventually.of_forall fun t => (Hc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (Eventually.of_forall fun t x => bN (x,t)) (F:=fun t => ∫ x : X, (F (x,t)).2)
  apply J
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0:ℝ) T := Ioo_mem_nhdsGT T0
  filter_upwards [ht] with t ht
  have EF : (∫ x : X, (F (x,t)).2) = ∫ x in B, (F (x,t)).2 := by
    symm
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    apply Eventually.of_forall
    intro x hx
    have h := flatPhysicalFlux_second i gs.continuous (F := greenTestField u f) (x,t)
    change (F (x,t)).2 = _
    rw [h]
    have hz := out x hx t ht
    have hg : gradient f (Pch (x,t)) = 0 := by unfold gradient; rw [fderiv_of_notMem_tsupport ℝ hz,map_zero]
    change gradient f (flatChart i g gs.continuous (x,t)) = 0 at hg
    simp [greenTestField,hg,image_eq_zero_of_notMem_tsupport hz,graphPoissonProjected]
  rw [EF]
  have I (j : Fin d) : Integrable (fun x => K j t x*G (i.succAbove j) t x) ρ :=
    (linear_L2_integrable_bound ((wm t).mul (coord j).measurable).aestronglyMeasurable
      (fun x => (norm_mul_le _ _).trans (mul_le_mul (bW _) (coef j x) (norm_nonneg _) W0))
      (G (i.succAbove j) t)).1
  have IS : Integrable (fun x => H t x*S t x) ρ := (linear_L2_integrable_bound
    (Hc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable (fun x => bN (x,t)) (S t)).1
  have IB : Integrable (fun x => (w t x*q x)*G i t x) ρ :=
    (linear_L2_integrable_bound ((wm t).aestronglyMeasurable.mul qm)
      (fun x => (norm_mul_le _ _).trans (mul_le_mul (bW _) (qb x) (norm_nonneg _) W0)) (G i t)).1
  calc
    _ = ∫ x, (H t x*S t x-(w t x*q x)*G i t x)+∑ j : Fin d, K j t x*G (i.succAbove j) t x ∂ρ := ?_
    _ = _ := by
      have HA := integral_add (IS.sub IB)
        (integrable_finset_sum (Finset.univ : Finset (Fin d)) (fun j _ => I j))
      have HS := integral_sub IS IB
      have HJ := integral_finset_sum (Finset.univ : Finset (Fin d)) (fun j _ => I j)
      exact HA.trans (congrArg₂ (· + ·) HS HJ)

  apply integral_congr_ae
  have eqs := ae_all_iff.mpr (fun j => rep j t ht)
  filter_upwards [eqs,sr t ht,ae_restrict_mem hB] with x hx hS hB'
  let v := A.symm (gradient (u ∘ C) (A (x,t)))
  have vT (j : Fin d) : G (i.succAbove j) t x = v.1 j := by
    calc
      _ = gradient (u ∘ C) (A (x,t)) (i.succAbove j) :=
        (hx (i.succAbove j)).trans (euclidean_gradient_coordinate_inner _ _)
      _ = v.1 j := (rellichVerticalSplit_fst_coord i _ j).symm
  have vV : G i t x = v.2 := by
    calc
      _ = gradient (u ∘ C) (A (x,t)) i := (hx i).trans (euclidean_gradient_coordinate_inner _ _)
      _ = v.2 := (rellichVerticalSplit_snd_coord i _).symm
  change (F (x,t)).2 = H t x*S t x-(w t x*q x)*G i t x+∑ j : Fin d, K j t x*G (i.succAbove j) t x
  rw [hS,vV,flat_greenTest_second i gs (x,t) (us x hB' t ht)]
  simp_rw [vT,K]
  change u (Pch (x,t))*H t x-w t x*(q x*v.2-inner ℝ (gradient g x) v.1) =
    H t x*u (Pch (x,t))-w t x*q x*v.2+∑ j : Fin d, w t x*(gradient g x) j*v.1 j
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply,conj_trivial]
  simp_rw [mul_comm (v.1 _) ((gradient g x) _),mul_assoc]
  rw [← Finset.mul_sum]
  ring

#print axioms actual_green_test_inward_moment
end
end WassersteinHarmonicMapUniqueness
