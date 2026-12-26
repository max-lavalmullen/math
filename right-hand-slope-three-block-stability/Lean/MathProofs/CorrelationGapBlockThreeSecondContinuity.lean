import MathProofs.CorrelationGapBlockThreeSecondWeights
import Mathlib.Analysis.SpecificLimits.Basic
namespace MathProofs.CorrelationGapBlockThreeSecondWeights
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem det_at_limit (eC eD:ℝ):det 0 (6/7) eC eD=72/49:=by
  norm_num [det,a1,b1,a2,b2]

theorem det_continuous (eC eD:ℝ):Continuous (fun p:ℝ×ℝ=>det p.1 p.2 eC eD):=by
  unfold det a1 b1 a2 b2
  fun_prop

theorem alpha_continuousAt (eC eD:ℝ):
    ContinuousAt (fun p:ℝ×ℝ=>alpha p.1 p.2 eC eD) ((0:ℝ),(6/7:ℝ)):=by
  unfold alpha
  apply ContinuousAt.div
  · unfold v b1 b2
    fun_prop
  · exact (det_continuous eC eD).continuousAt
  · norm_num [det_at_limit]

theorem central_continuousAt (eC eD:ℝ):
    ContinuousAt (fun p:ℝ×ℝ=>central p.1 p.2 eC eD) ((0:ℝ),(6/7:ℝ)):=by
  unfold central
  apply ContinuousAt.div
  · unfold a2 v a1
    fun_prop
  · exact (det_continuous eC eD).continuousAt
  · norm_num [det_at_limit]

theorem beta_continuousAt (eC eD:ℝ):
    ContinuousAt (fun p:ℝ×ℝ=>beta p.1 p.2 eC eD) ((0:ℝ),(6/7:ℝ)):=by
  unfold beta
  have H:=alpha_continuousAt eC eD
  have K:=central_continuousAt eC eD
  fun_prop

theorem high_continuousAt (eC eD:ℝ):
    ContinuousAt (fun p:ℝ×ℝ=>centralHigh p.1 p.2 eC eD) ((0:ℝ),(6/7:ℝ)):=by
  unfold centralHigh
  have H:=alpha_continuousAt eC eD
  have K:=beta_continuousAt eC eD
  have J:=central_continuousAt eC eD
  fun_prop

theorem weights_tendsto (t a:ℕ→ℝ)(Ht:Tendsto t atTop (𝓝 0))(Ha:Tendsto a atTop (𝓝 (6/7)))
    (eC eD:ℝ):
    Tendsto (fun n=>alpha (t n) (a n) eC eD) atTop (𝓝 (49/54)) ∧
    Tendsto (fun n=>beta (t n) (a n) eC eD) atTop (𝓝 (35/216)) ∧
    Tendsto (fun n=>central (t n) (a n) eC eD) atTop (𝓝 (7/36)) ∧
    Tendsto (fun n=>centralHigh (t n) (a n) eC eD) atTop (𝓝 (29/36)):=by
  have H:=Ht.prodMk_nhds Ha
  obtain ⟨A,B,C,D⟩:=limiting_weights eC eD
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [Function.comp_def,A] using (alpha_continuousAt eC eD).tendsto.comp H
  · simpa only [Function.comp_def,B] using (beta_continuousAt eC eD).tendsto.comp H
  · simpa only [Function.comp_def,C] using (central_continuousAt eC eD).tendsto.comp H
  · simpa only [Function.comp_def,D] using (high_continuousAt eC eD).tendsto.comp H

theorem eventual_positive_weights (t a:ℕ→ℝ)(Ht:Tendsto t atTop (𝓝 0))(Ha:Tendsto a atTop (𝓝 (6/7)))
    (eC eD:ℝ):
    ∀ᶠ n in atTop,0<alpha (t n) (a n) eC eD ∧ 0<beta (t n) (a n) eC eD ∧
      0<central (t n) (a n) eC eD ∧ 0<centralHigh (t n) (a n) eC eD ∧ det (t n) (a n) eC eD≠0:=by
  obtain ⟨A,B,C,D⟩:=weights_tendsto t a Ht Ha eC eD
  have T:=((det_continuous eC eD).continuousAt (x:=((0:ℝ),(6/7:ℝ)))).tendsto.comp (Ht.prodMk_nhds Ha)
  have E:Tendsto (fun n=>det (t n) (a n) eC eD) atTop (𝓝 (72/49)):=by
    simpa only [Function.comp_def,det_at_limit] using T
  filter_upwards [A.eventually (eventually_gt_nhds (by norm_num:(0:ℝ)<49/54)),
    B.eventually (eventually_gt_nhds (by norm_num:(0:ℝ)<35/216)),
    C.eventually (eventually_gt_nhds (by norm_num:(0:ℝ)<7/36)),
    D.eventually (eventually_gt_nhds (by norm_num:(0:ℝ)<29/36)),
    E.eventually (eventually_gt_nhds (by norm_num:(0:ℝ)<72/49))] with n a b c d e
  exact ⟨a,b,c,d,ne_of_gt e⟩

#print axioms weights_tendsto
#print axioms eventual_positive_weights
end
end MathProofs.CorrelationGapBlockThreeSecondWeights
