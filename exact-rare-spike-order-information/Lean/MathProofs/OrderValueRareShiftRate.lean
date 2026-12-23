import MathProofs.OrderValueRareShiftSlopeData
import MathProofs.OrderValueRareSlopeRate
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

namespace OrderValue
open Set Filter
noncomputable section

private lemma shifted_slope_lipschitz_box :
    ∃ C : ℝ, 0≤C ∧
      ∀ x∈shiftInterval ×ˢ Icc (0:ℝ) (1/100), ∀ y∈shiftInterval ×ˢ Icc (0:ℝ) (1/100),
        |shiftedSlope y.1 y.2-shiftedSlope x.1 x.2|≤C*‖y-x‖ := by
  let D : ℝ × ℝ → ℝ := fun z => (25-11*z.1-2*z.1^2)*shiftPolyL z.1 z.2
  let F : ℝ × ℝ → ℝ := fun z => shiftedSlope z.1 z.2
  let K := shiftInterval ×ˢ Icc (0:ℝ) (1/100)
  let U := {z | D z ≠ 0}
  have DU : Continuous D := by dsimp [D,shiftPolyL]; fun_prop
  have OU : IsOpen U := isOpen_ne_fun DU continuous_const
  have KU : K⊆U := by
    intro z hz
    obtain ⟨h1,h2,_⟩ := shifted_balance_coefficient_bounds hz.1.1 hz.1.2 hz.2.1 hz.2.2
    exact (mul_pos (by linarith only [h1]) (by linarith only [h2])).ne'
  have CF : ContDiffOn ℝ 1 F U := by
    change ContDiffOn ℝ 1 (fun z : ℝ×ℝ => ((1-z.1)*shiftPolyU z.1 z.2)/D z) U
    apply ContDiffOn.fun_div
    · unfold shiftPolyU
      fun_prop
    · dsimp [D,shiftPolyL]
      fun_prop
    · exact fun _ h => h
  have cK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have memK : (optQ,(0:ℝ))∈K := ⟨optQ_mem_shiftInterval,⟨le_rfl,by norm_num⟩⟩
  have cn : ContinuousOn (fun z => ‖fderiv ℝ F z‖) K :=
    ((CF.continuousOn_fderiv_of_isOpen OU (by norm_num)).norm).mono KU
  obtain ⟨z,zK,zmax⟩ := cK.exists_isMaxOn ⟨_,memK⟩ cn
  refine ⟨‖fderiv ℝ F z‖,norm_nonneg _,?_⟩
  intro x hx y hy
  have dif : ∀ a∈K, DifferentiableAt ℝ F a := fun a ha =>
    ((CF.contDiffAt (OU.mem_nhds (KU ha))).differentiableAt (by norm_num))
  have cv : Convex ℝ K := (convex_Icc _ _).prod (convex_Icc _ _)
  simpa only [Real.norm_eq_abs] using
    cv.norm_image_sub_le_of_norm_fderiv_le dif (isMaxOn_iff.mp zmax) hx hy

theorem shifted_curve_quadratic_remainder :
    ∃ C : ℝ, 0≤C ∧ ∀ e, 0≤e → e≤1/100 → ∀ p∈shiftInterval,
      IsMinOn (fun q => shiftCurve q e) shiftInterval p →
      |p-optQ|≤30*C*e ∧
      |shiftCurve p e-(optRetain+e*shiftedSlope optQ 0)|≤
        (C+(15/2)*C^2)*e^2 := by
  obtain ⟨C,hC,L⟩ := shifted_slope_lipschitz_box
  refine ⟨C,hC,?_⟩
  intro e he hs p hp HM
  have heI : e ∈ Icc (0:ℝ) (1/100) := ⟨he,hs⟩
  have h0I : (0:ℝ) ∈ Icc (0:ℝ) (1/100) := ⟨le_rfl,by norm_num⟩
  have spatial := L (optQ,e) ⟨optQ_mem_shiftInterval,heI⟩ (p,e) ⟨hp,heI⟩
  have temporal := L (optQ,0) ⟨optQ_mem_shiftInterval,h0I⟩ (optQ,e) ⟨optQ_mem_shiftInterval,heI⟩
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
    Real.norm_eq_abs] at spatial
  rw [max_eq_left (abs_nonneg (p-optQ))] at spatial
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
    sub_zero,Real.norm_eq_abs,abs_of_nonneg he] at temporal
  rw [max_eq_right he] at temporal
  have HM' : IsMinOn (fun q => shiftedBase q+e*shiftedSlope q e) shiftInterval p := by
    apply isMinOn_iff.mpr
    intro q hq
    dsimp
    rw [← shift_curve_decompose hp he hs, ← shift_curve_decompose hq he hs]
    exact isMinOn_iff.mp HM q hq
  obtain ⟨A,B⟩ := quadratic_minimum_slope_rate shiftInterval shiftedBase shiftedSlope
    (κ:=1/30) (by norm_num) hC he shifted_base_optQ (shifted_base_gap hp) spatial temporal
    HM' optQ_mem_shiftInterval
  rw [shift_curve_decompose hp he hs]
  constructor
  · convert A using 1 <;> ring
  · convert B using 1 <;> ring

#print axioms shifted_curve_quadratic_remainder
end
end OrderValue
