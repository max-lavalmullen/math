import MathProofs.OrderValueRareFiniteBalanceSlack
import MathProofs.OrderValueShoulderMeanCap
namespace OrderValue
open MeasureTheory Filter Topology
noncomputable section

theorem rare_limit_integral_balance_slack {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (hy : Measurable Y)
    (iy : Integrable Y P) (pos : ∀ ω, 0≤Y ω) (b1 : integralStage P Y 0≤1)
    {a : ℝ} (a0 : 0<a) (a1 : a≤1)
    (inside : integralStage P Y a < 1) (above : 1 < a+integralStage P Y 0) :
    let G := integralStage P Y
    let H := hF (fun t=>t+a) G (fun t=>max 1 t)
    let R := rF (fun t=>t+a) G (fun t=>max 1 t)
    let d := G 1+G (1+a)-2*G ((1+(1+a))/2)
    optRetain*R+balanceWeight (2*d/a)*optRetain*|a+G 0+G a-2|/12≤H := by
  dsimp only
  let G := integralStage P Y
  let F := fun t : ℝ => t+a
  let Z := fun t : ℝ => max 1 t
  let e := fun n : ℕ => (1:ℝ)/((n:ℝ)+1)
  have e0 (n : ℕ) : 0<e n := by dsimp [e]; positivity
  have ez : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have approx (n : ℕ) : ∃ (k : ℕ) (S : Law k), mu S≤1 ∧
      stageLE G (stop S) (2*e n) ∧ stageLE (stop S) G (e n) := by
    obtain ⟨k,X,gx,xg⟩ := integral_stage_approx P Y hy iy pos (e0 n)
    have m := xg 0 0 0 le_rfl (by simp)
    rw [stop_zero_eq,add_zero,add_comm] at m
    have mx : mu X≤1+e n := by linarith only [m,b1]
    obtain ⟨S,mS,cap⟩ := cap_mean_uniform X (e0 n).le mx
    refine ⟨k,S,mS,?_,?_⟩
    · intro s t d d0 hh
      have A := gx s t d d0 hh
      have B := (cap t).2
      linarith only [A,B]
    · intro s t d d0 hh
      exact (cap s).1.trans (xg s t d d0 hh)
  choose k S mS left right using approx
  let g := fun n => stop (S n)
  have ez2 : Tendsto (fun n=>2*e n) atTop (𝓝 0) := by simpa only [mul_zero] using ez.const_mul (2:ℝ)
  have close : ∀ {f : ℕ → ℝ} {c : ℝ}, (∀ n, f n≤c+e n) →
      (∀ n, c≤f n+2*e n) → Tendsto f atTop (𝓝 c) := by
    intro f c h j
    apply tendsto_iff_dist_tendsto_zero.2
    apply squeeze_zero (fun _ => dist_nonneg) _ ez2
    intro n
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith only [h n,j n,(e0 n).le]
  have gt (t : ℝ) : Tendsto (fun n=>g n t) atTop (𝓝 (G t)) :=
    close (fun n => by simpa using right n t t 0 le_rfl (by simp))
      (fun n => by simpa using left n t t 0 le_rfl (by simp))
  have ff : stageLE F F 0 := by intro s t d _ h; dsimp [F]; linarith only [h]
  have zz : stageLE Z Z 0 := by
    intro s t d hd h
    have v := le_max_left (1:ℝ) t
    have w := le_max_right (1:ℝ) t
    dsimp [Z]
    exact max_le (by linarith only [hd,v]) (by linarith only [h,w])
  have ht : Tendsto (fun n=>hF F (g n) Z) atTop (𝓝 (hF F G Z)) := by
    apply close
    · intro n
      simpa using hF_le le_rfl (e0 n).le le_rfl ff (right n) zz
    · intro n
      simpa using hF_le le_rfl (by positivity : 0≤2*e n) le_rfl ff (left n) zz
  have rt : Tendsto (fun n=>rF F (g n) Z) atTop (𝓝 (rF F G Z)) := by
    apply close
    · intro n
      simpa using rF_le le_rfl (e0 n).le le_rfl ff (right n) zz
    · intro n
      simpa using rF_le le_rfl (by positivity : 0≤2*e n) le_rfl ff (left n) zz
  let d := G 1+G (1+a)-2*G ((1+(1+a))/2)
  let p := 2*d/a
  let pn := fun n=>2*tailTent (S n) a/a
  have dt : Tendsto (fun n=>tailTent (S n) a) atTop (𝓝 d) := by
    simpa only [d,g,shoulder_mixture_tent _ a0.le] using
      ((gt 1).add (gt (1+a))).sub ((gt ((1+(1+a))/2)).const_mul (2:ℝ))
  have pt : Tendsto pn atTop (𝓝 p) := (dt.const_mul (2:ℝ)).div_const a
  have p1 : p≤1 := by
    apply le_of_tendsto_of_tendsto' pt tendsto_const_nhds
    intro n
    obtain ⟨_,q1,_,_,dq,_,_⟩ := tail_summary (S n) a a0.le a1
    have m := mul_le_mul_of_nonneg_right q1 a0.le
    dsimp [pn]
    exact (div_le_iff₀ a0).2 (by linarith only [m,dq])
  have den : optRetain*((1+p)/2+(1-p))≠0 :=
    (mul_pos (by linarith only [optRetain_ge_nineteen_twentieths])
      (by linarith only [p1])).ne'
  have wt : Tendsto (fun n=>balanceWeight (pn n)) atTop (𝓝 (balanceWeight p)) := by
    have J : ContinuousAt balanceWeight p := by
      unfold balanceWeight
      fun_prop (disch := exact den)
    exact J.tendsto.comp pt
  have at0 : Tendsto (fun n=>a+g n 0) atTop (𝓝 (a+G 0)) := tendsto_const_nhds.add (gt 0)
  have uv : Tendsto (fun n=>|a+g n 0+g n a-2|) atTop (𝓝 |a+G 0+G a-2|) :=
    ((at0.add (gt a)).sub_const 2).abs
  have belowE : ∀ᶠ n in atTop, g n a < 1 := (gt a).eventually (gt_mem_nhds inside)
  have aboveE : ∀ᶠ n in atTop, 1 < a+g n 0 := at0.eventually (lt_mem_nhds above)
  change optRetain*rF F G Z+balanceWeight p*optRetain*|a+G 0+G a-2|/12≤hF F G Z
  apply le_of_tendsto_of_tendsto
    ((rt.const_mul optRetain).add (((wt.mul_const optRetain).mul uv).div_const 12)) ht
  filter_upwards [belowE,aboveE] with n lo hi
  have HH : 1≤a+mu (S n) := by simpa only [g,stop_zero_eq] using hi.le
  simpa only [F,Z,g,pn,stop_zero_eq] using
    rare_limit_finite_balance_slack (S n) a0 a1 (mS n) lo.le HH

#print axioms rare_limit_integral_balance_slack
end
end OrderValue
