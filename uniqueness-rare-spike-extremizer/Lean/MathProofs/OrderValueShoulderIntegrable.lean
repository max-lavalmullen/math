import MathProofs.OrderValueShoulderMixture
import MathProofs.OrderValueShoulderMeanCap
namespace OrderValue
open MeasureTheory
noncomputable section

theorem rare_limit_arbitrary_integrable_shoulder {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (hy : Measurable Y)
    (iy : Integrable Y P) (pos : ∀ ω, 0≤Y ω) (b1 : integralStage P Y 0≤1)
    {a : ℝ} (a0 : 0≤a) (a1 : a≤1) :
    optRetain*rF (fun t=>t+a) (integralStage P Y) (fun t=>max 1 t) ≤
      hF (fun t=>t+a) (integralStage P Y) (fun t=>max 1 t) := by
  let F := fun t : ℝ => t+a
  let G := integralStage P Y
  let Z := fun t : ℝ => max 1 t
  change optRetain*rF F G Z ≤ hF F G Z
  have hF0 : stageLE F F 0 := by intro s t d _ h; dsimp [F]; linarith only [h]
  have hZ0 : stageLE Z Z 0 := by
    intro s t d hd h
    have v := le_max_left (1:ℝ) t
    have w := le_max_right (1:ℝ) t
    dsimp [Z]
    exact max_le (by linarith only [hd,v]) (by linarith only [h,w])
  by_contra! goal
  let gap := optRetain*rF F G Z-hF F G Z
  have gap0 : 0<gap := sub_pos.mpr goal
  let e := gap/4
  have e0 : 0<e := div_pos gap0 (by norm_num)
  obtain ⟨n,X,gx,xg⟩ := integral_stage_approx P Y hy iy pos e0
  have m := xg 0 0 0 le_rfl (by simp)
  rw [stop_zero_eq,add_zero,add_comm] at m
  have mx : mu X≤1+e := by linarith only [m,b1]
  obtain ⟨S,mS,cap⟩ := cap_mean_uniform X e0.le mx
  have gS : stageLE G (stop S) (2*e) := by
    intro s t d d0 hh
    have A := gx s t d d0 hh
    have B := (cap t).2
    linarith only [A,B]
  have Sg : stageLE (stop S) G e := by
    intro s t d d0 hh
    exact (cap s).1.trans (xg s t d d0 hh)
  have R := rF_le (by norm_num) (by linarith only [e0] : 0≤2*e)
    (by norm_num) hF0 gS hZ0
  have H := hF_le (by norm_num) e0.le (by norm_num) hF0 Sg hZ0
  have U := mul_le_mul_of_nonneg_left R opt_retention_bounds.1
  have K := mul_le_mul_of_nonneg_right opt_retention_bounds.2 (show 0≤2*e by linarith only [e0])
  have L := rare_limit_arbitrary_finite_shoulder S a0 a1 mS
  change optRetain*rF F (stop S) Z≤hF F (stop S) Z at L
  have J : 4*e=gap := by dsimp [e]; ring
  dsimp [gap] at J
  nlinarith only [U,K,H,L,J,e0]

theorem rare_limit_integrable_attainment :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (a : ℝ),
      0≤a ∧ a≤1 ∧ Measurable nonnegId ∧ Integrable nonnegId P ∧
      (∀ x, 0≤nonnegId x) ∧ integralStage P nonnegId 0≤1 ∧
      0<rF (fun t=>t+a) (integralStage P nonnegId) (fun t=>max 1 t) ∧
      optRetain*rF (fun t=>t+a) (integralStage P nonnegId) (fun t=>max 1 t)=
        hF (fun t=>t+a) (integralStage P nonnegId) (fun t=>max 1 t) := by
  obtain ⟨a,l,u,q,a0,a1,l0,l1,u1,q0,q1,b1,H⟩ := shoulder_general_attains_in_limit
  have u0 : 0≤u := by linarith only [u1]
  let Y := two q l u q0 q1 l0 u0
  have G : stop Y=shoulderGeneral l u q := by
    funext t
    exact (two_calc q l u t q0 q1 l0 u0).2
  have Y0 : mu Y≤1 := ((two_calc q l u 0 q0 q1 l0 u0).1).trans_le b1
  refine ⟨atomicMeasure Y,inferInstance,a,a0,a1,measurable_id.max measurable_const,
    integrable_atomic Y _,fun _ => le_max_right _ _,?_⟩
  rw [atomic_nonnegId_stage]
  refine ⟨(stop_zero_eq Y).trans_le Y0,?_⟩
  rw [G]
  exact H

#print axioms rare_limit_integrable_attainment

#print axioms rare_limit_arbitrary_integrable_shoulder
end
end OrderValue
