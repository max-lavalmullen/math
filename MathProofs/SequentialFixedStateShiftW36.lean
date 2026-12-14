import MathProofs.SequentialJointRiskSplitW36

open scoped Topology
open Set MeasureTheory Filter
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 2500000

def fixedStateWeight (b w u z : ℝ) := negShiftStateJet 0 b w u z
def fixedStateJet (i : Fin 3) (a b w : ℝ) (p : ℝ × ℝ) :=
  let g := fixedStateWeight b w p.1 p.2
  if i = 0 then g*shiftedPhi p.1 a p.2
  else if i = 1 then g*shiftedPhi₁ p.1 a p.2
  else g*shiftedPhi₂ p.1 a p.2

theorem fixedStateWeight_exp (b w u z : ℝ) (hw : w ∈ Ioo 0 1) :
    let X := b*u*z
    let K := 2*((1-w)/w)*Real.exp (b^2*u^2/2)
    let P := Real.exp X
    let N := Real.exp (-X)
    b*u^3*(2*N+K)*(4+K*(P+N))/(P+N+K)^3 = fixedStateWeight b w u z := by
  let X := b*u*z
  let Y := b^2*u^2/2
  let P := Real.exp X
  let N := Real.exp (-X)
  let Q := Real.exp (-Y)
  let I := Real.exp Y
  let K := 2*((1-w)/w)*I
  have hP : 0 < P := Real.exp_pos _
  have hN : 0 < N := Real.exp_pos _
  have hQ : 0 < Q := Real.exp_pos _
  have hK : 0 ≤ K := by
    unfold K
    exact mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le)) (Real.exp_nonneg _)
  have hD : 0 < P+N+K := by linarith
  have hPN : P*N=1 := by dsimp [P,N]; rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hQI : Q*I=1 := by dsimp [Q,I]; rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  have hM : gapMix w (gapLikelihood b u z) = (w*Q/2)*(P+N+K) := by
    unfold gapMix gapLikelihood
    rw [Real.cosh_eq]
    change 1-w+w*(Q*((P+N)/2)) = (w*Q/2)*(P+N+K)
    unfold K
    field_simp [hw.1.ne']
    linear_combination (4*w*(w-1)) * hQI
  have hF : riskMixRatio b w u z = (P-N)/(P+N+K) := by
    unfold riskMixRatio gapLikelihoodOdd
    rw [Real.sinh_eq,hM]
    change w*(Q*((P-N)/2)) / ((w*Q/2)*(P+N+K)) = _
    field_simp [hD.ne',hQ.ne',hw.1.ne'] <;> ring
  have hR : riskMixPositive b w u z = (P+N)/(P+N+K) := by
    unfold riskMixPositive
    rw [hM]
    unfold gapLikelihood
    rw [Real.cosh_eq]
    change w*(Q*((P+N)/2))/((w*Q/2)*(P+N+K)) = _
    field_simp [hD.ne',hQ.ne',hw.1.ne'] <;> ring
  change b*u^3*(2*N+K)*(4+K*(P+N))/(P+N+K)^3 = _
  unfold fixedStateWeight negShiftStateJet
  simp only [zero_mul,add_zero]
  rw [hF,hR]
  let D := P+N+K
  have hD0 : D ≠ 0 := hD.ne'
  change b*u^3*(2*N+K)*(4+K*(P+N))/D^3 =
    b*u^3*(1-(P-N)/D)*((P+N)/D-((P-N)/D)^2)
  have hNF : 1-(P-N)/D = (2*N+K)/D := by field_simp [hD0]; dsimp [D]; ring
  have hNu : (P+N)*D-(P-N)^2 = 4+K*(P+N) := by
    dsimp [D]
    linear_combination 4*hPN
  have hVar : (P+N)/D-((P-N)/D)^2=(4+K*(P+N))/D^2 := by
    rw [←hNu]
    field_simp [hD0] <;> ring
  rw [hNF,hVar]
  field_simp [hD0] <;> ring <;> simp

private theorem foldWeightIntegral {f : ℝ → ℝ} (hf : Integrable f) :
    (∫ z, f z) = ∫ z in Ioi (0:ℝ), f z+f (-z) := by
  have hneg := integral_comp_neg_Ioi (0:ℝ) f
  rw [neg_zero] at hneg
  have hfneg : Integrable (fun z ↦ f (-z)) :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp hf.aestronglyMeasurable).mpr hf
  rw [integral_add hf.integrableOn hfneg.integrableOn,hneg,←compl_Ioi]
  exact (integral_add_compl measurableSet_Ioi hf).symm

theorem fixedStateWeight_bounds (b w u z : ℝ) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hw : w ∈ Ioo 0 1) :
    fixedStateWeight b w u z ∈ Icc 0 (2*b*u^3) := negShiftStateJet_bounds hb hu hw

private theorem fixedStateWeight_continuous (b w : ℝ) (hw : w ∈ Ioo 0 1) :
    Continuous (fun p : ℝ × ℝ ↦ fixedStateWeight b w p.1 p.2) :=
  continuous_negShiftStateJet 0 b w hw

theorem fixedStateJet_continuous (i : Fin 3) (a b w : ℝ) (hw : w ∈ Ioo 0 1) :
    Continuous (fixedStateJet i a b w) := by
  have hg := fixedStateWeight_continuous b w hw
  unfold fixedStateJet
  split_ifs
  all_goals simp only [shiftedPhi,shiftedPhi₁,shiftedPhi₂,phi]
  all_goals fun_prop

theorem fixedGaussianBounds (a A u z : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (ha : |a| ≤ A) :
    ‖shiftedPhi u a z‖ ≤ gaussianJetEnvelope A z ∧
    ‖shiftedPhi₁ u a z‖ ≤ gaussianJetEnvelope A z := by
  have hA := (abs_nonneg a).trans ha
  have hU : |u| ≤ 1 := by simpa [abs_of_nonneg hu.1] using hu.2
  have hqa : |u*a| ≤ A := by rw [abs_mul]; simpa using (mul_le_mul_of_nonneg_right hU (abs_nonneg a)).trans (by simpa using ha)
  have hqaz : |u*a*z| ≤ A*|z| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hqa (abs_nonneg z)
  have hE : -(u*a)^2/2+(u*a)*z ≤ A*|z| := by
    linarith only [hqaz,le_abs_self (u*a*z),sq_nonneg (u*a)]
  have hφ : ‖shiftedPhi u a z‖ ≤ phi z*Real.exp (A*|z|) := by
    rw [Real.norm_eq_abs,shiftedPhi,abs_of_pos (phi_pos _),gauss_shift_factor,mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) (phi_pos _).le
  have hx : |z-u*a| ≤ |z|+A := (abs_sub _ _).trans (add_le_add_left hqa _)
  have hφ₁ : ‖shiftedPhi₁ u a z‖ ≤ (|z|+A)*(phi z*Real.exp (A*|z|)) := by
    rw [shiftedPhi₁,norm_mul,norm_mul,Real.norm_eq_abs u,Real.norm_eq_abs (z-u*a)]
    have h : |u| * |z-u*a| ≤ |z|+A :=
      ((mul_le_mul_of_nonneg_right hU (abs_nonneg _)).trans_eq (one_mul _)).trans hx
    exact mul_le_mul h hφ (norm_nonneg _) (by positivity)
  have hExp : 1 ≤ 20*Real.exp (2*(1+A)) := by
    have : 1 ≤ Real.exp (2*(1+A)) := Real.one_le_exp (by linarith)
    linarith
  have hExpZ : 1+|z|+A ≤ Real.exp (2*(1+A)+2*|z|) := by
    linarith only [Real.add_one_le_exp (2*(1+A)+2*|z|),hA,abs_nonneg z]
  have hbase : 0 ≤ phi z*Real.exp (A*|z|) := mul_nonneg (phi_pos _).le (Real.exp_nonneg _)
  have hEnd : (1+|z|+A)*(phi z*Real.exp (A*|z|)) ≤ gaussianJetEnvelope A z := by
    unfold gaussianJetEnvelope
    rw [show (A+2)*|z|=A*|z|+2*|z| by ring,Real.exp_add]
    rw [Real.exp_add] at hExpZ
    have h := mul_le_mul_of_nonneg_right hExpZ hbase
    have hp : 0 ≤ Real.exp (2*(1+A))*Real.exp (2*|z|)*(phi z*Real.exp (A*|z|)) :=
      mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) hbase
    calc
      _ ≤ _ := h
      _ ≤ 20*(Real.exp (2*(1+A))*Real.exp (2*|z|)*(phi z*Real.exp (A*|z|))) := by linarith
      _ = _ := by ring
  constructor
  · have h : (1:ℝ) ≤ 1+|z|+A := by linarith [abs_nonneg z]
    have hh := mul_le_mul_of_nonneg_right h hbase
    rw [one_mul] at hh
    exact hφ.trans (hh.trans hEnd)
  · exact hφ₁.trans ((mul_le_mul_of_nonneg_right (by linarith) hbase).trans hEnd)

theorem fixedStateJet_integrable (i : Fin 3) (hi : i ≠ 2) (a b w : ℝ) (hb : 0 ≤ b)
    (hw : w ∈ Ioo 0 1) : Integrable (fixedStateJet i a b w) gaussianRiskWindow := by
  apply ((gaussianJetEnvelope_prod_integrable (abs_nonneg a)).const_mul (2*b)).mono'
    (fixedStateJet_continuous i a b w hw).aestronglyMeasurable
  filter_upwards [gaussianRiskWindow_date] with p hp
  have hU : p.1 ∈ Icc (0:ℝ) 1 := ⟨hp.1.le,hp.2⟩
  have hW := fixedStateWeight_bounds b w p.1 p.2 hb hU.1 hw
  have hT : ‖fixedStateWeight b w p.1 p.2‖ ≤ 2*b := by
    rw [Real.norm_eq_abs,abs_of_nonneg hW.1]
    have hu3 : p.1^3 ≤ 1 := by simpa using pow_le_pow_left₀ hU.1 hU.2 3
    simpa only [mul_one] using hW.2.trans (mul_le_mul_of_nonneg_left hu3 (mul_nonneg (by norm_num) hb))
  obtain ⟨h₀,h₁⟩ := fixedGaussianBounds a |a| p.1 p.2 hU le_rfl
  fin_cases i
  · change ‖fixedStateJet 0 a b w p‖ ≤ _
    rw [show fixedStateJet 0 a b w p = fixedStateWeight b w p.1 p.2*shiftedPhi p.1 a p.2 by rfl,norm_mul]
    exact mul_le_mul hT h₀ (norm_nonneg _) (by positivity)
  · change ‖fixedStateJet 1 a b w p‖ ≤ _
    rw [show fixedStateJet 1 a b w p = fixedStateWeight b w p.1 p.2*shiftedPhi₁ p.1 a p.2 by rfl,norm_mul]
    exact mul_le_mul hT h₁ (norm_nonneg _) (by positivity)
  · exact (hi rfl).elim

theorem fixedStateWeight_shift (a b w u z : ℝ) :
    negShiftStateJet a b w u z = fixedStateWeight b w u (z+a*u) := by
  simp [negShiftStateJet,fixedStateWeight]

theorem fixedStateJet_zero_eq (a b w : ℝ) (hb : 0 ≤ b) (hw : w ∈ Ioo 0 1) :
    (∫ p, fixedStateJet 0 a b w p ∂gaussianRiskWindow) =
      (∫ p, negShiftStateDensity a b w p ∂halfStateWindow) := by
  have hF := fixedStateJet_integrable 0 (by decide) a b w hb hw
  have hS : Integrable (negShiftStateDensity a b w) halfStateWindow := by
    have hp : Integrable (fun p : ℝ × ℝ ↦ (4*b)*phi p.2) halfStateWindow := by
      unfold halfStateWindow
      exact (integrable_const (μ:=volume.restrict (Ioc (0:ℝ) 1)) (4*b)).mul_prod integrable_phi.restrict
    have hφ : Continuous (fun p : ℝ × ℝ ↦ (4*b)*phi p.2) := by unfold phi; fun_prop
    have hC := continuous_negShiftStateJet a b w hw
    have hD := hC.comp (by fun_prop : Continuous (fun p : ℝ × ℝ ↦ (p.1,-p.2)))
    have hd : Continuous (negShiftStateDensity a b w) := by
      unfold negShiftStateDensity
      exact ((by unfold phi; fun_prop : Continuous (fun p : ℝ × ℝ ↦ phi p.2)).mul (hC.add hD))
    apply hp.mono' hd.aestronglyMeasurable
    unfold halfStateWindow
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hd.norm.measurable hφ.measurable)).mpr
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioc] with u hu
    apply Eventually.of_forall
    intro z
    have h := negShiftStateDensity_le a b w hb (u,z) ⟨hu.1.le,hu.2⟩ hw
    simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
  unfold gaussianRiskWindow at hF ⊢
  unfold halfStateWindow at hS ⊢
  rw [integral_prod _ hF,integral_prod _ hS]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioc] with u hu
  let f := fun z ↦ phi z*negShiftStateJet a b w u z
  have hf : Integrable f := by
    have hC := (continuous_negShiftStateJet a b w hw).comp
      (by fun_prop : Continuous (fun z : ℝ ↦ (u,z)))
    apply (integrable_phi.const_mul (2*b*u^3)).mono'
      ((by unfold phi; fun_prop : Continuous phi).mul hC).aestronglyMeasurable
    exact Eventually.of_forall fun z ↦ by
      have h := negShiftStateJet_bounds (a:=a) (z:=z) hb hu.1.le hw
      change ‖phi z*negShiftStateJet a b w u z‖ ≤ _
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (phi_pos _),abs_of_nonneg h.1]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left h.2 (phi_pos z).le
  have hT : (∫ z, fixedStateJet 0 a b w (u,z)) = ∫ z, f z := by
    rw [←integral_add_right_eq_self (fun z ↦ fixedStateJet 0 a b w (u,z)) (a*u)]
    apply integral_congr_ae
    exact Eventually.of_forall fun z ↦ by
      simp only [fixedStateJet,ite_true,shiftedPhi,f,fixedStateWeight_shift]
      rw [show z+a*u-u*a=z by ring]
      ring
  rw [hT,foldWeightIntegral hf]
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by dsimp [f,negShiftStateDensity]; rw [phi_even]; ring

#print axioms fixedStateWeight_exp
#print axioms fixedStateJet_zero_eq
end
end MathProofs.SequentialRobustLearning
