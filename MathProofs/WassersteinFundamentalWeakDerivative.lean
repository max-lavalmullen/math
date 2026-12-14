import MathProofs.WassersteinArbitraryTestFlux
import MathProofs.WassersteinFundamentalValueMass
import MathProofs.WassersteinLocalClassicalGradient

/-! The classical first derivative of the fundamental potential is its
global weak derivative: the puncture term goes to zero in all dimensions
at least two, including the logarithmic planar case. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure InnerProductSpace
open scoped Topology ContDiff ENNReal InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "Φ" => (sourceFundamentalPotential (0:E))
local notation "G" => (gradient Φ)

theorem sourceFundamentalPotential_locallyIntegrable_at_zero (hd : 2 ≤ d) :
    LocallyIntegrable Φ ℒ := by
  have h : ContinuousOn Φ ({(0:E)}ᶜ) := by
    intro x hx
    exact (sourceFundamentalPotential_contDiffAt (show x ≠ 0 from hx)).continuousAt.continuousWithinAt
  have l := h.locallyIntegrableOn (μ:=ℒ) isClosed_singleton.isOpen_compl.measurableSet
  intro x
  by_cases hx : x = 0
  · subst x
    exact ⟨ball 0 1,ball_mem_nhds _ zero_lt_one,
      (sourceFundamentalPotential_value_integrable_small_ball_at_zero hd zero_lt_one le_rfl).1⟩
  · obtain ⟨s,sn,si⟩ := l x (show x ∈ {(0:E)}ᶜ from hx)
    exact ⟨s, (isClosed_singleton.isOpen_compl.nhdsWithin_eq (show x ∈ {(0:E)}ᶜ from hx)) ▸ sn,si⟩

theorem sourceFundamentalPotential_direction_locallyIntegrable_at_zero (hd : 2 ≤ d) (e : E) :
    LocallyIntegrable (fun x ↦ fderiv ℝ Φ x e) ℒ := by
  intro x
  refine ⟨ball 0 (‖x‖+1),isOpen_ball.mem_nhds (by simp [mem_ball,dist_zero_right]),?_⟩
  have ig := sourceFundamentalPotential_gradient_integrable_on_ball_at_zero (d:=d) hd
    (show 0 < ‖x‖+1 by positivity)
  have ga := (sourceFlux_gradient_aestronglyMeasurable hd).mono_measure
    (Measure.restrict_le_self (s:=ball (0:E) (‖x‖+1)))
  have J : AEStronglyMeasurable (fun y ↦ inner ℝ (G y) e) ((ℒ).restrict (ball 0 (‖x‖+1))) :=
    ga.inner aestronglyMeasurable_const
  have eq (y : E) : inner ℝ (G y) e = fderiv ℝ Φ y e := gradient_inner_eq_fderiv _ _ _
  simp_rw [← eq]
  exact (ig.mul_const ‖e‖).mono' J (ae_of_all _ fun _ ↦ norm_inner_le_norm _ _)

set_option maxHeartbeats 1600000 in
theorem sourceFundamentalPotential_weakDirectionalDerivative_at_zero (hd : 2 ≤ d) (e : E) :
    weakDirectionalDerivative ℒ univ e Φ (fun x ↦ fderiv ℝ Φ x e) := by
  intro ψ ps pc _
  let T (f : E → ℝ) := (∫ x : E, Φ x * fderiv ℝ f x e ∂ℒ) +
    (∫ x : E, fderiv ℝ Φ x e * f x ∂ℒ)
  have li := sourceFundamentalPotential_locallyIntegrable_at_zero hd
  have gi := sourceFundamentalPotential_direction_locallyIntegrable_at_zero hd e
  have iF {f : E → ℝ} (fs : ContDiff ℝ ∞ f) (fc : HasCompactSupport f) :
      Integrable (fun x ↦ Φ x * fderiv ℝ f x e) ℒ := by
    have co := (fs.continuous_fderiv (by simp)).clm_apply (continuous_const (y:=e))
    have cp := (fc.fderiv ℝ).comp_left (g:=fun A : E →L[ℝ] ℝ ↦ A e) (by simp)
    simpa only [smul_eq_mul,mul_comm] using li.integrable_smul_left_of_hasCompactSupport co cp
  have iG {f : E → ℝ} (fs : ContDiff ℝ ∞ f) (fc : HasCompactSupport f) :
      Integrable (fun x ↦ fderiv ℝ Φ x e * f x) ℒ := by
    simpa only [smul_eq_mul,mul_comm] using gi.integrable_smul_left_of_hasCompactSupport fs.continuous fc
  have hAdd {u v : E → ℝ} (us : ContDiff ℝ ∞ u) (uc : HasCompactSupport u)
      (vs : ContDiff ℝ ∞ v) (vc : HasCompactSupport v) :
      T (u+v) = T u+T v := by
    have E1 (x : E) : Φ x*fderiv ℝ (u+v) x e =
        Φ x*fderiv ℝ u x e + Φ x*fderiv ℝ v x e := by
      rw [fderiv_add (us.differentiable (by simp) x) (vs.differentiable (by simp) x),
        ContinuousLinearMap.add_apply,mul_add]
    unfold T
    simp_rw [E1,Pi.add_apply,mul_add]
    rw [integral_add (iF us uc) (iF vs vc),integral_add (iG us uc) (iG vs vc)]
    ring
  have off : weakDirectionalDerivative ℒ ({(0:E)}ᶜ) e Φ (fun x ↦ fderiv ℝ Φ x e) :=
    local_smooth_weakDirectionalDerivative isClosed_singleton.isOpen_compl
      (fun x hx ↦ ((contDiffAt_infty.mp (sourceFundamentalPotential_contDiffAt
        (show x ≠ 0 from hx)) 1).contDiffWithinAt)) e
  obtain ⟨A,hA,bdA⟩ := shrinkingRadialCutoff_fderiv_bound (d:=d)
  obtain ⟨B,bdB⟩ := pc.exists_bound_of_continuous ps.continuous
  obtain ⟨D,bdD⟩ := (pc.fderiv (𝕜:=ℝ)).exists_bound_of_continuous (ps.continuous_fderiv (by simp))
  have hB : 0 ≤ B := (norm_nonneg _).trans (bdB 0)
  have hD : 0 ≤ D := (norm_nonneg _).trans (bdD 0)
  let C := (d:ℝ)*(ℒ).real (ball 0 1)*(4/((3:ℝ)/2))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hF : 0 ≤ fundamentalFluxConstant d := (fundamentalFluxConstant_pos hd).le
  have hb : ∀ s : ℝ, 0 < s → s ≤ 1 →
      |T ψ| ≤ (‖e‖*(D+A*B)*C + ‖e‖*B*fundamentalFluxConstant d)*s := by
    intro s sp s1
    let r := s^2
    have rp : 0 < r := by dsimp [r]; positivity
    have r1 : r ≤ 1 := by dsimp [r]; nlinarith [mul_nonneg sp.le (sub_nonneg.mpr s1)]
    let χ := shrinkingRadialCutoff (d:=d) r
    let u (x : E) := χ x*ψ x
    let w (x : E) := (1-χ x)*ψ x
    have χs := shrinkingRadialCutoff_smooth (d:=d) r
    obtain ⟨χc,χS⟩ := shrinkingRadialCutoff_support (d:=d) rp
    have us : ContDiff ℝ ∞ u := χs.mul ps
    have uc : HasCompactSupport u := χc.mul_right
    have uS : tsupport u ⊆ ball (0:E) r := (tsupport_mul_subset_left (f:=χ) (g:=ψ)).trans χS
    have ws : ContDiff ℝ ∞ w := (contDiff_const.sub χs).mul ps
    have wc : HasCompactSupport w := pc.mul_left
    have wa : tsupport w ⊆ {(0:E)}ᶜ := by
      intro x hx
      by_contra hn
      have h : x = 0 := by simpa using hn
      subst x
      refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
      filter_upwards [shrinkingRadialCutoff_eventually_one (d:=d) rp] with y hy
      simp [w,show χ y = 1 from hy]
    have eT : T ψ = T u := by
      have eq : ψ = u+w := by funext x; change ψ x = χ x*ψ x+(1-χ x)*ψ x; ring
      have wz := off w ws wc wa
      have z : T w = 0 := by unfold T; rw [wz,neg_add_cancel]
      calc
        T ψ = T (u+w) := congrArg T eq
        _ = T u+T w := hAdd (u:=u) (v:=w) us uc ws wc
        _ = T u := by rw [z,add_zero]
    have gradL (x : E) : ‖fderiv ℝ u x‖ ≤ D+A*B/r := by
      unfold u
      rw [fderiv_fun_mul (χs.differentiable (by simp) x) (ps.differentiable (by simp) x)]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_smul,Real.norm_eq_abs]
      calc
        _ ≤ 1*D + B*(A/r) :=
          add_le_add (mul_le_mul (shrinkingRadialCutoff_abs_le_one x) (bdD x) (norm_nonneg _) zero_le_one)
            (mul_le_mul (bdB x) (bdA r rp x) (norm_nonneg _) hB)
        _ = _ := by ring
    have U (x : E) : |u x| ≤ B := by
      rw [show u x = χ x*ψ x from rfl,abs_mul]
      simpa only [one_mul, Real.norm_eq_abs] using mul_le_mul (shrinkingRadialCutoff_abs_le_one x)
        (bdB x) (norm_nonneg _) zero_le_one
    have IΦ := sourceFundamentalPotential_value_integrable_small_ball_at_zero hd rp r1
    have IG := sourceFundamentalPotential_gradient_integrable_on_ball_at_zero (d:=d) hd rp
    have A1 : |∫ x : E, Φ x*fderiv ℝ u x e ∂ℒ| ≤ ‖e‖*(D+A*B/r)*(C*r^((3:ℝ)/2)) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=ball (0:E) r)
        (fun x hx ↦ by simp [fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (uS h))]),← Real.norm_eq_abs]
      have cn : 0 ≤ ‖e‖*(D+A*B/r) := by positivity
      calc
        _ ≤ ∫ x in ball (0:E) r, (‖e‖*(D+A*B/r))*|Φ x| ∂ℒ := by
          apply norm_integral_le_of_norm_le (IΦ.1.abs.const_mul _)
          apply ae_of_all
          intro x
          have J := (ContinuousLinearMap.le_opNorm (fderiv ℝ u x) e).trans
            (mul_le_mul_of_nonneg_right (gradL x) (norm_nonneg e))
          rw [norm_mul,Real.norm_eq_abs, mul_comm (‖e‖*(D+A*B/r))]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          rw [mul_comm ‖e‖]
          exact J
        _ ≤ _ := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (IΦ.2.trans_eq (by dsimp [C]; ring)) cn
    have A2 : |∫ x : E, fderiv ℝ Φ x e*u x ∂ℒ| ≤ (‖e‖*B)*(fundamentalFluxConstant d*r) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=ball (0:E) r)
        (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (uS h))]),← Real.norm_eq_abs]
      calc
        _ ≤ ∫ x in ball (0:E) r, (‖e‖*B)*‖G x‖ ∂ℒ := by
          apply norm_integral_le_of_norm_le (IG.const_mul _)
          apply ae_of_all
          intro x
          rw [norm_mul,← gradient_inner_eq_fderiv,Real.norm_eq_abs (u x)]
          calc
            _ ≤ (‖G x‖*‖e‖)*B := mul_le_mul (norm_inner_le_norm _ _) (U x) (abs_nonneg _) (by positivity)
            _ = _ := by ring
        _ = _ := by
          rw [integral_const_mul,sourceFundamentalPotential_gradient_ball_mass_at_zero hd rp]
          unfold fundamentalFluxConstant
          ring
    have rpow : r^((3:ℝ)/2) = s^3 := by
      dsimp [r]
      rw [← Real.rpow_natCast s 2,← Real.rpow_mul sp.le]
      convert Real.rpow_natCast s 3 using 2 <;> norm_num
    have sb : s^3 ≤ s := by
      nlinarith [mul_nonneg (pow_nonneg sp.le 2) (sub_nonneg.mpr s1),
        mul_nonneg sp.le (sub_nonneg.mpr s1)]
    have eA : ‖e‖*(D+A*B/r)*(C*r^((3:ℝ)/2)) = ‖e‖*(D*C*s^3+A*B*C*s) := by
      rw [rpow]
      dsimp [r]
      field_simp [sp.ne']
      <;> ring
    have b1 : ‖e‖*(D*C*s^3+A*B*C*s) ≤ (‖e‖*(D+A*B)*C)*s := by
      have H := mul_le_mul_of_nonneg_left sb (mul_nonneg hD hC)
      calc
        _ ≤ ‖e‖*(D*C*s+A*B*C*s) :=
          mul_le_mul_of_nonneg_left (add_le_add_right H _) (norm_nonneg _)
        _ = _ := by ring
    have b2 : (‖e‖*B)*(fundamentalFluxConstant d*r) ≤ (‖e‖*B*fundamentalFluxConstant d)*s := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (by dsimp [r]; nlinarith [mul_nonneg sp.le (sub_nonneg.mpr s1)]) (by positivity)
    rw [eT]
    unfold T
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add (A1.trans (eA.trans_le b1)) (A2.trans b2)
      _ = _ := by ring
  have j : |T ψ| ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let K := ‖e‖*(D+A*B)*C + ‖e‖*B*fundamentalFluxConstant d
    obtain ⟨s,sp,hsmall⟩ := exists_pos_mul_lt hε K
    let t := min s 1
    have tp : 0 < t := lt_min sp zero_lt_one
    have t1 : t ≤ 1 := min_le_right _ _
    have K0 : 0 ≤ K := by dsimp [K]; positivity
    rw [zero_add]
    exact (hb t tp t1).trans (le_trans (by
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) K0) hsmall.le)
  exact eq_neg_of_add_eq_zero_left (abs_eq_zero.mp (le_antisymm j (abs_nonneg _)))

#print axioms sourceFundamentalPotential_weakDirectionalDerivative_at_zero
end
end WassersteinHarmonicMapUniqueness
