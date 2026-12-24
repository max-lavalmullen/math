import MathProofs.OrderValueKnotDirectionBound
import MathProofs.OrderValueBoundedDirectionMargin
namespace OrderValue
open Set Filter Topology
noncomputable section

/-- Bounded clustered knot laws satisfy the sharp uniform first-order
local margin, with no fixed shape or rate family assumed. -/
theorem knot_sequence_margin {n:ℕ}(X:ℕ→KnotBundle n)(L:KnotLabels n)(K M:ℝ)
    (e:ℕ→ℝ)(g:ℕ→ℝ→ℝ)
    (Kp:0≤K)(Mp:0≤M)(ep:∀ᶠ k in atTop,0<e k)(et:Tendsto e atTop (𝓝 0))
    (gp:∀ᶠ k in atTop,FourthProfile (g k))
    (dlip:∀ᶠ k in atTop,StageLip (jointStageD (g k) (e k)))
    (good:∀ᶠ k in atTop,KnotGood (X k) L (Real.sqrt 102) K (e k) M):
    let A:=fun k=>knotBundleStage (X k) 0
    let B:=fun k=>knotBundleStage (X k) 1
    let C:=fun k=>knotBundleStage (X k) 2
    let E:=fun k=>jointStageD (g k) (e k)
    (∀ᶠ k in atTop,∀ i:Fin 19,
       fourPanel (B k) (C k) (E k) i∈Icc (0:ℝ) K ∧
       fourPanel (A k) (C k) (E k) i∈Icc (0:ℝ) K ∧
       fourPanel (A k) (B k) (E k) i∈Icc (0:ℝ) K)→
    ∀ η>0,∀ᶠ k in atTop,
      0<r4F (A k) (B k) (C k) (E k) ∧ jointMargin/jointR0-η≤
       (h4F (A k) (B k) (C k) (E k)/r4F (A k) (B k) (C k) (E k)-jointRho)/e k:=by
  dsimp only
  intro panel η ηp
  let s:=Real.sqrt (102:ℝ)
  let D:=fun k=>knotDirection (X k) L s (e k)
  have Dv:∀ᶠ k in atTop,DirectionValid (D k) K:=by
    filter_upwards [good,ep] with k hk ek
    exact knot_direction_valid (X k) L s K (e k) M ek hk
  have hr:s^2=102:=Real.sq_sqrt (by norm_num)
  have ss:0≤s:=Real.sqrt_nonneg _
  have sl:10<s:=by by_contra! h;nlinarith only [hr,h,ss,mul_nonneg ss (show 0≤10-s by linarith)]
  have su:s<11:=by by_contra! h;nlinarith only [hr,h,ss,mul_nonneg ss (show 0≤s-11 by linarith)]
  have q0:0≤jQ s:=by unfold jQ;linarith
  have q1:jQ s≤1:=by unfold jQ;linarith
  have Db:∀ᶠ k in atTop,∀ j,|D k j|≤1+K+6*M:=by
    filter_upwards [good,ep] with k hk ek
    exact knot_direction_coordinates (X k) L s K (e k) M ek Mp Kp q0 q1 hk
  have eq:∀ᶠ k in atTop, knotBundleStage (X k) 0=compactA s (D k) (e k) ∧
     knotBundleStage (X k) 1=compactB s (D k) (e k) ∧ knotBundleStage (X k) 2=compactC (D k) (e k):=by
    filter_upwards [good,ep] with k hk ek
    refine ⟨?_,?_,?_⟩ <;> funext t
    · exact (knot_direction_stage_exact (X k) L s K (e k) M ek hk t).1
    · exact (knot_direction_stage_exact (X k) L s K (e k) M ek hk t).2.1
    · exact (knot_direction_stage_exact (X k) L s K (e k) M ek hk t).2.2
  have P:∀ᶠ k in atTop,∀ i:Fin 19,
    fourPanel (compactB s (D k) (e k)) (compactC (D k) (e k)) (jointStageD (g k) (e k)) i∈Icc (0:ℝ) K ∧
    fourPanel (compactA s (D k) (e k)) (compactC (D k) (e k)) (jointStageD (g k) (e k)) i∈Icc (0:ℝ) K ∧
    fourPanel (compactA s (D k) (e k)) (compactB s (D k) (e k)) (jointStageD (g k) (e k)) i∈Icc (0:ℝ) K:=by
    filter_upwards [panel,eq] with k p he
    simpa only [he.1,he.2.1,he.2.2] using p
  have H:=compact_bounded_direction_margin D K (1+K+6*M) e g Dv Kp Db ep et gp dlip P η ηp
  filter_upwards [H,eq] with k hk he
  simpa only [he.1,he.2.1,he.2.2] using hk

#print axioms knot_sequence_margin
end
end OrderValue
