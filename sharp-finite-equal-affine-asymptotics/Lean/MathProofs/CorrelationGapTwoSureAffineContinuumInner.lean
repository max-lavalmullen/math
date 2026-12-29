import MathProofs.CorrelationGapTwoSureAffineSubsetMesh
import MathProofs.CorrelationGapTwoSureAffineSubsetBound
namespace MathProofs.TwoSureAffineEnvelope
open Finset MeasureTheory intervalIntegral Set
open scoped Interval
noncomputable section
set_option maxHeartbeats 0
variable {ι:Type*} [DecidableEq ι]

def stageAt (r q z:ℝ):ℝ:=r+max (q-z) 0
def contMean (r q:ℝ):ℝ:=∫ p in (0:ℝ)..1,stageAt r q (p*r)
def contHidden (r q v:ℝ):ℝ:=max q (contMean r v)
def contRevealed (r q v:ℝ):ℝ:=∫ p in (0:ℝ)..1,max q (stageAt r v (p*r))

theorem max_pair_bound (a b c d E:ℝ)(A:|a-c| ≤ E)(B:|b-d| ≤ E):
    |max a b-max c d| ≤ E:=by
  have A' := abs_le.mp A
  have B' := abs_le.mp B
  apply abs_le.mpr
  constructor
  · have C:max c d ≤ max a b+E:=max_le
      (by linarith only [A'.1,le_max_left a b])
      (by linarith only [B'.1,le_max_right a b])
    linarith only [C]
  · have C:max a b ≤ max c d+E:=max_le
      (by linarith only [A'.2,le_max_left c d])
      (by linarith only [B'.2,le_max_right c d])
    linarith only [C]

theorem max_fixed_lip (q x y:ℝ):|max q x-max q y| ≤ |x-y|:=by
  apply max_pair_bound
  · simp
  · rfl

theorem stageAt_z_lip (r q x y:ℝ):|stageAt r q x-stageAt r q y| ≤ |x-y|:=by
  unfold stageAt
  have E:=max_pair_bound (q-x) 0 (q-y) 0 |x-y|
    (by rw [show q-x-(q-y)=-(x-y) by ring,abs_neg]) (by simp)
  rwa [show r+max (q-x) 0-(r+max (q-y) 0)=max (q-x) 0-max (q-y) 0 by ring]

theorem radial_stage_eq (r q p:ℝ):stageAt r q (p*r)=max r (q+(1-p)*r):=by
  unfold stageAt
  by_cases E:0 ≤ q-p*r
  · rw [max_eq_left E,max_eq_right (by linarith only [E])]
    ring
  · rw [max_eq_right (le_of_not_ge E),max_eq_left (by linarith only [E])]
    ring

theorem radial_stage_lip (r s q p:ℝ)(p0:0 ≤ p)(p1:p ≤ 1):
    |stageAt r q (p*r)-stageAt s q (p*s)| ≤ |r-s|:=by
  rw [radial_stage_eq,radial_stage_eq]
  apply max_pair_bound
  · rfl
  · rw [show q+(1-p)*r-(q+(1-p)*s)=(1-p)*(r-s) by ring,abs_mul,
      abs_of_nonneg (sub_nonneg.mpr p1)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)

theorem contMean_lip (r s q:ℝ):|contMean r q-contMean s q| ≤ |r-s|:=by
  exact integral_abs_bound _ _ _ (by unfold stageAt;fun_prop) (by unfold stageAt;fun_prop)
    (fun p hp=>radial_stage_lip r s q p hp.1 hp.2)

theorem contHidden_lip (r s q v:ℝ):|contHidden r q v-contHidden s q v| ≤ |r-s|:=by
  exact (max_fixed_lip q _ _).trans (contMean_lip r s v)

theorem contRevealed_lip (r s q v:ℝ):|contRevealed r q v-contRevealed s q v| ≤ |r-s|:=by
  exact integral_abs_bound _ _ _ (by unfold stageAt;fun_prop) (by unfold stageAt;fun_prop)
    (fun p hp=>(max_fixed_lip q _ _).trans (radial_stage_lip r s v p hp.1 hp.2))

theorem contHidden_cont (q v:ℝ):Continuous (fun r:ℝ=>contHidden r q v):=by
  have L:LipschitzWith 1 (fun r:ℝ=>contHidden r q v):=by
    rw [lipschitzWith_iff_dist_le_mul]
    intro r s
    simpa [Real.dist_eq] using contHidden_lip r s q v
  exact L.continuous

theorem contRevealed_cont (q v:ℝ):Continuous (fun r:ℝ=>contRevealed r q v):=by
  have L:LipschitzWith 1 (fun r:ℝ=>contRevealed r q v):=by
    rw [lipschitzWith_iff_dist_le_mul]
    intro r s
    simpa [Real.dist_eq] using contRevealed_lip r s q v
  exact L.continuous

theorem hidden_inner_mesh (S:Finset ι)(a:ι→ℝ)(e q v:ℝ)(e0:0 ≤ e)
    (A:∀i∈S,0 ≤ a i ∧ a i ≤ e):
    |hiddenOuter S a q v-contHidden (total a S) q v| ≤ Real.sqrt (e*total a S)/2:=by
  have E:=inner_subset_mesh S a e e0 A (stageAt (total a S) v) (by unfold stageAt;fun_prop)
    (fun x y _ _=>stageAt_z_lip _ _ x y)
  have M:avg (wMask S) (stage (total a S) v (zMask S a))=
      ∑T∈S.powerset,permWeight S T*stageAt (total a S) v (total a T):=by
    unfold avg wMask stage zMask stageAt pos
    exact Finset.sum_coe_sort S.powerset (fun T:Finset ι=>permWeight S T*(total a S+max (v-total a T) 0))
  unfold hiddenOuter contHidden
  apply (max_fixed_lip q _ _).trans
  rw [M]
  exact E

theorem revealed_inner_mesh (S:Finset ι)(a:ι→ℝ)(e q v:ℝ)(e0:0 ≤ e)
    (A:∀i∈S,0 ≤ a i ∧ a i ≤ e):
    |revealedOuter S a q v-contRevealed (total a S) q v| ≤ Real.sqrt (e*total a S)/2:=by
  have E:=inner_subset_mesh S a e e0 A (fun z=>max q (stageAt (total a S) v z))
    (by unfold stageAt;fun_prop) (fun x y _ _=>(max_fixed_lip q _ _).trans (stageAt_z_lip _ _ x y))
  have M:revealedOuter S a q v=∑T∈S.powerset,permWeight S T*max q (stageAt (total a S) v (total a T)):=by
    unfold revealedOuter avg wMask stage zMask stageAt pos
    exact Finset.sum_coe_sort S.powerset (fun T:Finset ι=>permWeight S T*max q (total a S+max (v-total a T) 0))
  rw [M]
  exact E

#print axioms radial_stage_lip
#print axioms contHidden_lip
#print axioms contRevealed_lip
#print axioms hidden_inner_mesh
#print axioms revealed_inner_mesh
end
end MathProofs.TwoSureAffineEnvelope
