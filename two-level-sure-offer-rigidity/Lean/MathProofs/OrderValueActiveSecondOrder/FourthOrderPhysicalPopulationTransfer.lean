import MathProofs.OrderValueActiveSecondOrder.FourthOrderPopulationBinary
import MathProofs.OrderValueActiveSecondOrder.ThirdOrderHighSurplus
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000

/-- Transferring a nonnegative vector to a nearby vector with slightly
larger maximum costs at most the normalized pointwise additive error. -/
theorem normalized_population_perturbation (s a M K E:ℝ)
    (Mp:0<M)(MK:M≤K)(ss:0≤s)(sM:s≤M)(sa:s≤a)(aK:a≤K)
    (D:a-s≤E)(C:K-M≤E):
    |a/K-s/M|≤E/M:=by
  have Kp:0<K:=Mp.trans_le MK
  have E0:0≤E:=(sub_nonneg.mpr sa).trans D
  have X:a/K-s/M=(a-s)/K-(s/M)*((K-M)/K):=by field_simp [Kp.ne',Mp.ne'];ring
  have P:0≤(a-s)/K:=div_nonneg (sub_nonneg.mpr sa) Kp.le
  have Q:0≤(s/M)*((K-M)/K):=mul_nonneg (div_nonneg ss Mp.le) (div_nonneg (sub_nonneg.mpr MK) Kp.le)
  have P1:(a-s)/K≤E/K:=div_le_div_of_nonneg_right D Kp.le
  have Q1:(s/M)*((K-M)/K)≤E/K:=by
    have H:s/M≤1:=(div_le_one Mp).mpr sM
    have L:0≤(K-M)/K:=div_nonneg (sub_nonneg.mpr MK) Kp.le
    have J:(s/M)*((K-M)/K)≤(K-M)/K:=by simpa using mul_le_mul_of_nonneg_right H L
    exact J.trans (div_le_div_of_nonneg_right C Kp.le)
  rw [X]
  exact (abs_le.mpr ⟨by linarith only [P,Q1],by linarith only [Q,P1]⟩).trans
    (div_le_div_of_nonneg_left E0 Mp MK)

variable {ι:Type*}[DecidableEq ι]
/-- The gap between physical sure amounts and stage surpluses is uniformly
bounded by a stage-defect budget. Both populations use their own maximum. -/
theorem sure_stage_population_transfer (F:ℝ→ℝ)(hF:StageShape F)
    (lip:∀ a b:ℝ,a≤b → F b≤F a+(b-a))
    (A:Finset ι)(c:ι→NNReal)(B d:ℝ)(dp:0<d)(dB:d≤B)(Bd:B≤3*d)
    (bounds:∀ i∈A,(c i:ℝ)≤B)(active:∀ i∈A,B≤F (c i))
    (Mp:0<F (top c A)-B):
    let M:=F (top c A)-B
    let K:=top c A+F 0-B
    let E:=3*stageDefect F d
    0<K ∧ M≤K ∧ K-M≤E ∧
    (∀ i∈A,0≤(c i:ℝ)+F 0-B ∧ (c i:ℝ)+F 0-B≤K ∧
      |((c i:ℝ)+F 0-B)/K-(F (c i)-B)/M|≤E/M):=by
  dsimp only
  let M:=F (top c A)-B
  let K:=top c A+F 0-B
  let E:=3*stageDefect F d
  have B0:0≤B:=dp.le.trans dB
  have tB:top c A≤B:=top_le c B0 bounds
  have defectBound:∀ x:ℝ,0≤x → x≤B → 0≤stageDefect F x ∧ stageDefect F x≤E:=by
    intro x x0 xb
    have L:=lip x B xb
    have U:=stageDefect_scale hF d B d dp le_rfl dB Bd
    constructor
    · unfold stageDefect;linarith only [hF.upper x x0]
    · unfold stageDefect at *
      dsimp [E,stageDefect]
      linarith
  have D:=defectBound (top c A) (top_nonneg _ _) tB
  have MK:M≤K:=by unfold stageDefect at D;dsimp [M,K];linarith only [D.1]
  have C:K-M≤E:=by unfold stageDefect at D;dsimp [M,K];linarith only [D.2]
  refine ⟨Mp.trans_le MK,MK,C,?_⟩
  intro i hi
  let s:=F (c i)-B
  let a:ℝ:=(c i:ℝ)+F 0-B
  have ss:0≤s:=sub_nonneg.mpr (active i hi)
  have sM:s≤M:=sub_le_sub_right (hF.mono (le_top c hi)) _
  have aK:a≤K:=by dsimp [a,K];linarith only [le_top c hi]
  have DD:=defectBound (c i) (NNReal.coe_nonneg _) (bounds i hi)
  have sa:s≤a:=by unfold stageDefect at DD;dsimp [s,a];linarith only [DD.1]
  have D':a-s≤E:=by unfold stageDefect at DD;dsimp [s,a];linarith only [DD.2]
  exact ⟨ss.trans sa,aK,normalized_population_perturbation s a M K E Mp MK ss sM sa aK D' C⟩

#print axioms normalized_population_perturbation
#print axioms sure_stage_population_transfer
end
end HeterogeneousSure
end OrderValue
