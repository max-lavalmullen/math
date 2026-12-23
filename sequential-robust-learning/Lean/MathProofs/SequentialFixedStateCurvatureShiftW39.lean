import MathProofs.SequentialFixedStateCurvatureW36
import MathProofs.SequentialGaussianFactoredGapTail
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open scoped Topology
open Set MeasureTheory Filter
namespace MathProofs.SequentialRobustLearning
noncomputable section

/-- The Gaussian factor in the differentiated state term is independent
of the signal strength after translation and positive-half-line folding. -/
def shiftedFixedStateFirstW39 (a b w u z : ℝ) : ℝ :=
  u*z*phi z*(fixedStateWeight b w u (z+a*u)-fixedStateWeight b w u (-z+a*u))

private theorem fold_shifted_state_w39 {f : ℝ → ℝ} (hf : Integrable f) :
    (∫ z, f z) = ∫ z in Ioi (0:ℝ), f z+f (-z) := by
  have hneg := integral_comp_neg_Ioi (0:ℝ) f
  rw [neg_zero] at hneg
  have hfneg : Integrable (fun z ↦ f (-z)) :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp hf.aestronglyMeasurable).mpr hf
  rw [integral_add hf.integrableOn hfneg.integrableOn,hneg,←compl_Ioi]
  exact (integral_add_compl measurableSet_Ioi hf).symm

theorem shiftedFixedStateFirst_eq_w39 (a b w : ℝ) (hb : 0 ≤ b) (hw : w ∈ Ioo 0 1) :
    fixedStateJetInt 1 a b w =
      ∫ u in Ioc (0:ℝ) 1, ∫ z in Ioi (0:ℝ), shiftedFixedStateFirstW39 a b w u z := by
  have hF := fixedStateJet_integrable 1 (by decide) a b w hb hw
  unfold fixedStateJetInt gaussianRiskWindow at *
  rw [integral_prod _ hF]
  apply integral_congr_ae
  filter_upwards [hF.prod_right_ae] with u hu
  let f : ℝ → ℝ := fun z ↦ fixedStateJet 1 a b w (u,z+a*u)
  have hf : Integrable f := by
    exact ((measurePreserving_add_right (volume : Measure ℝ) (a*u)).integrable_comp hu.aestronglyMeasurable).mpr hu
  have hTrans : (∫ z, fixedStateJet 1 a b w (u,z)) = ∫ z, f z :=
    (integral_add_right_eq_self (fun z ↦ fixedStateJet 1 a b w (u,z)) (a*u)).symm
  rw [hTrans,fold_shifted_state_w39 hf]
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by
    simp only [f,fixedStateJet,show (1 : Fin 3) ≠ 0 by decide,ite_false,ite_true,shiftedPhi₁,shiftedPhi,
      shiftedFixedStateFirstW39]
    rw [show z+a*u-u*a=z by ring,show -z+a*u-u*a= -z by ring,phi_even]
    ring

theorem continuous_shiftedFixedStateFirst_w39 (a b w : ℝ) (hw : w ∈ Ioo 0 1) :
    Continuous (fun p : ℝ × ℝ ↦ shiftedFixedStateFirstW39 a b w p.1 p.2) := by
  have h := continuous_negShiftStateJet 0 b w hw
  have hA := h.comp (by fun_prop : Continuous (fun p : ℝ × ℝ ↦ (p.1,p.2+a*p.1)))
  have hB := h.comp (by fun_prop : Continuous (fun p : ℝ × ℝ ↦ (p.1,-p.2+a*p.1)))
  have hN : Continuous (fun p : ℝ × ℝ ↦ p.1*p.2*phi p.2) := by unfold phi; fun_prop
  exact hN.mul (hA.sub hB)

theorem shiftedFixedStateFirst_bound_w39 {a b w u z : ℝ} (hb : 0 ≤ b)
    (hu : u ∈ Icc 0 1) (hz : 0 ≤ z) (hw : w ∈ Ioo 0 1) :
    |shiftedFixedStateFirstW39 a b w u z| ≤ (2*b)*(z*phi z) := by
  have hP := fixedStateWeight_bounds b w u (z+a*u) hb hu.1 hw
  have hM := fixedStateWeight_bounds b w u (-z+a*u) hb hu.1 hw
  have hD : |fixedStateWeight b w u (z+a*u)-fixedStateWeight b w u (-z+a*u)| ≤ 2*b*u^3 := by
    apply abs_le.mpr
    constructor
    · linarith only [hP.1,hM.2]
    · linarith only [hP.2,hM.1]
  have hZ : 0 ≤ z*phi z := mul_nonneg hz (phi_pos z).le
  have hU : u^3 ≤ 1 := by
    simpa using pow_le_pow_left₀ hu.1 hu.2 3
  have hBU : 2*b*u^3 ≤ 2*b := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ 2*b)
  unfold shiftedFixedStateFirstW39
  rw [abs_mul,show u*z*phi z = u*(z*phi z) by ring,abs_of_nonneg (mul_nonneg hu.1 hZ)]
  exact (mul_le_mul (by simpa using mul_le_mul_of_nonneg_right hu.2 hZ)
    (hD.trans hBU) (abs_nonneg _) hZ).trans_eq (by ring)

theorem firstMoment_tail_w39 (c : ℝ) (hc : 0 ≤ c) :
    IntegrableOn (fun z ↦ z*phi z) (Ioi c) ∧ (∫ z in Ioi c, z*phi z) = phi c := by
  have hInf : Tendsto phi atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop (α := ℝ) two_ne_zero).const_mul_atTop_of_neg
      (show -(1:ℝ)/2 < 0 by norm_num)
    have hE : Tendsto (fun x : ℝ ↦ -(x^2)/2) atTop atBot :=
      h.congr' (Eventually.of_forall (fun _ ↦ by ring))
    unfold phi
    simpa only [zero_div] using (Real.tendsto_exp_atBot.comp hE).div_const (Real.sqrt (2*Real.pi))
  have hD (z : ℝ) (_ : z ∈ Ici c) : HasDerivAt (fun x ↦ -phi x) (z*phi z) z := by
    convert (hasDerivAt_phi z).neg using 1
    ring
  have hp (z : ℝ) (hz : z ∈ Ioi c) : 0 ≤ z*phi z :=
    mul_nonneg (hc.trans hz.le) (phi_pos z).le
  have ht : Tendsto (fun z ↦ -phi z) atTop (𝓝 0) := by simpa using hInf.neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hD hp ht,?_⟩
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg' hD hp ht

theorem shiftedFixedStateFirst_tail_w39 {a b w u : ℝ} (hb : b ∈ Icc 0 (9/4))
    (hu : u ∈ Icc 0 1) (hw : w ∈ Ioo 0 1) :
    |∫ z in Ioi (6:ℝ), shiftedFixedStateFirstW39 a b w u z| ≤ (1:ℝ)/10^7 := by
  obtain ⟨hI,hM⟩ := firstMoment_tail_w39 6 (by norm_num)
  have hB : ∀ᵐ z ∂ volume.restrict (Ioi (6:ℝ)),
      ‖shiftedFixedStateFirstW39 a b w u z‖ ≤ (2*b)*(z*phi z) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with z hz
    rw [Real.norm_eq_abs]
    exact shiftedFixedStateFirst_bound_w39 hb.1 hu ((by norm_num : (0:ℝ) ≤ 6).trans (Set.mem_Ioi.mp hz).le) hw
  have H := norm_integral_le_of_norm_le (hI.const_mul (2*b)) hB
  change ‖∫ z in Ioi (6:ℝ), shiftedFixedStateFirstW39 a b w u z‖ ≤
    (∫ z in Ioi (6:ℝ), (2*b)*(z*phi z)) at H
  rw [Real.norm_eq_abs,integral_const_mul,hM] at H
  calc
    _ ≤ 2*b*phi 6 := H
    _ ≤ (9/2)*(3/8:ℝ)^18 := mul_le_mul (by linarith [hb.2])
      phi_at_gap_cutoff (phi_pos _).le (by norm_num)
    _ ≤ _ := by norm_num

#print axioms shiftedFixedStateFirst_eq_w39
#print axioms shiftedFixedStateFirst_tail_w39
end
end MathProofs.SequentialRobustLearning
