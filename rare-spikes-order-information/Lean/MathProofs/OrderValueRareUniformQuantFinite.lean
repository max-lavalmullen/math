import MathProofs.OrderValueRareFiniteCentral
import MathProofs.OrderValueRareLowFinite
import MathProofs.OrderValueRareSmallMeanGap
import MathProofs.OrderValueRareQuantBox
import MathProofs.OrderValueRareUniformExactFinite
import MathProofs.OrderValueRareHighContinuation
import MathProofs.OrderValueRareSignedError

namespace OrderValue
open MeasureTheory
noncomputable section

/-- For sufficiently small spike probabilities, no finitely supported shoulder
beats the exact limiting worst-case retention. The permissible probability is uniform
over the spike mean and shoulder law. -/
theorem rare_uniform_quant_finite :
    ∃ ε : ℝ, 0<ε ∧ ∀ {n : ℕ} (Y : Law n) (b1 : mu Y≤1)
      {a e : ℝ} (a0 : 0≤a) (a1 : a≤1) (e0 : 0<e) (e1 : e≤1), e≤ε →
      optRetain*rF (stop (rare a e a0 e0 e1)) (stop Y) (fun t=>max 1 t)+e/3600 ≤
        hF (stop (rare a e a0 e0 e1)) (stop Y) (fun t=>max 1 t) := by
  obtain ⟨δ,d0,compact⟩ := rare_central_compact_transfer (C:=2) (by norm_num)
  refine ⟨min δ (1/100),lt_min d0 (by norm_num),?_⟩
  intro n Y b1 a e a0 a1 e0 e1 ee
  have sm : e≤1/100 := ee.trans (min_le_right _ _)
  let P := atomicMeasure Y
  let G := integralStage P nonnegId
  let F := fun t : ℝ=>t+a
  let Z := fun t : ℝ=>max 1 t
  let S := stop (rare a e a0 e0 e1)
  let H := hF F G Z
  let R := rF F G Z
  let He := hF S G Z
  let Re := rF S G Z
  have GY : G=stop Y := atomic_nonnegId_stage Y
  have bG : G 0≤1 := by rw [GY,stop_zero_eq]; exact b1
  have iy : Integrable nonnegId P := integrable_atomic Y nonnegId
  have hy : Measurable nonnegId := measurable_id.max measurable_const
  have pos (t : ℝ) : 0≤nonnegId t := le_max_right t 0
  suffices E : optRetain*Re+e/3600≤He by simpa only [Re,He,S,Z,GY] using E
  by_cases spike : 2*e≤a
  swap
  · have sa : e/3600≤1-optRetain-a := by
      linarith only [lt_of_not_ge spike,sm,optRetain_le_twentyfour_twentyfifths]
    have V := rare_small_mean_gap P nonnegId iy a0 e0 e1
    change optRetain*Re+(1-optRetain-a)≤He at V
    linarith only [V,sa]
  have oneR : 1≤Re := rare_revealed_one_le P nonnegId iy a e a0 e0 e1
  have strict (c : ℝ) (c0 : 0≤c) (c1 : c≤1) (cg : 27/28≤c)
      (base : c*R≤H) : optRetain*Re+e/3600≤He := by
    have T := rare_scaled_transfer P nonnegId iy bG a0 a1 e0 e1 spike c0 c1 base
    change c*Re≤He+((5-3*c)/6)*e at T
    have D := mul_le_mul_of_nonneg_right optRetain_le_twentyfour_twentyfifths
      (by linarith only [oneR] : 0≤Re)
    have C := mul_le_mul_of_nonneg_right cg (by linarith only [oneR] : 0≤Re)
    have J := mul_le_mul_of_nonneg_left oneR (show (0:ℝ)≤27/28-24/25 by norm_num)
    have K := mul_le_mul_of_nonneg_right (show (5-3*c)/6≤(5-3*(27/28:ℝ))/6 by
      linarith only [cg]) e0.le
    linarith only [T,D,C,J,K,sm]
  by_cases high : 1<stop Y a
  · apply strict (27/28) (by norm_num) (by norm_num) le_rfl
    simpa only [R,H,GY,F,Z] using rare_limit_high_finite Y a0 a1 b1 high.le
  by_cases low : a+mu Y<1
  · apply strict (48/49) (by norm_num) (by norm_num) (by norm_num)
    simpa only [R,H,GY,F,Z] using rare_limit_low_finite Y a0 a1 low.le
  have ap : 0<a := by linarith only [spike,e0]
  let v : CentralVector := ![a,2*tailTent Y a/a,mu Y,stop Y a,tailGain Y,H,R]
  have raw := finite_affine_central_tuple Y ap a1 b1
    (le_of_not_gt high) (le_of_not_gt low)
  have Hv : H=hF F (stop Y) Z := by dsimp only [H]; rw [GY]
  have Rv : R=rF F (stop Y) Z := by dsimp only [R]; rw [GY]
  have vOK : (∀ i, v i∈Set.Icc 0 3) ∧ v∈centralConstraints := by
    simpa only [v,Hv,Rv,F,Z] using raw
  have err := rare_signed_spike_error P nonnegId iy bG a0 e0 e1
  change H-optRetain*R-e≤He-optRetain*Re at err
  have err' : centralGap v-2*e≤He-optRetain*Re-e/3600 := by
    have C : centralGap v=H-optRetain*R := rfl
    rw [C]
    linarith only [err,e0]
  have loc : v∈centralWindow → 0≤He-optRetain*Re-e/3600 := by
    intro wv
    simp only [centralWindow,v,Set.mem_inter_iff,Set.mem_setOf_eq,
      Matrix.cons_val_succ,Matrix.cons_val_zero] at wv
    rcases wv with ⟨⟨⟨⟨⟨⟨⟨pp,p1⟩,al⟩,bb⟩,bu⟩,ff⟩,ww⟩,ab⟩
    have G0 : G 0=mu Y := by rw [GY,stop_zero_eq]
    have G1 : G 1=1+tailGain Y := by rw [GY]; exact stop_one_tail Y
    have Gp : 2*(G 1+G (1+a)-2*G ((1+(1+a))/2))/a=2*tailTent Y a/a := by
      rw [GY,shoulder_mixture_tent Y a0]
    change 6/5<a+mu Y at ab
    have finiteAbove : 1≤a+G 0-e*G 0 := by
      have cap := mul_le_mul_of_nonneg_left bG e0.le
      rw [G0] at cap ⊢
      have cap' : e*mu Y≤e := by simpa only [mul_one] using cap
      linarith only [cap',ab,sm]
    have V := rare_finite_spike_quant_in_box P nonnegId hy iy pos a0 a1 e0 e1
      spike (by change 7/10≤G 0; rw [G0]; exact bb.le) bG
      (by change G 1≤11/10; rw [G1]; exact ff.le)
      (by change G a<1; rw [GY]; exact ww) finiteAbove
      (by dsimp only; change 0≤2*(G 1+G (1+a)-2*G ((1+(1+a))/2))/a ∧
           2*(G 1+G (1+a)-2*G ((1+(1+a))/2))/a≤1/3
          rw [Gp]; exact ⟨pp.le,p1.le⟩)
    change optRetain*Re+e/3600≤He at V
    linarith only [V]
  have result := compact e (ee.trans (min_le_left _ _)) v vOK.1 vOK.2
    (He-optRetain*Re-e/3600) err' loc
  linarith only [result]

#print axioms rare_uniform_quant_finite
end
end OrderValue
