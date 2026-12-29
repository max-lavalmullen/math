import MathProofs.CorrelationGapTwoSureAffineSubsetLaw
namespace MathProofs.TwoSureAffineEnvelope
open Finset MeasureTheory intervalIntegral Set
open scoped Interval
noncomputable section
set_option maxHeartbeats 0

variable {ι:Type*} [DecidableEq ι]
def total (a:ι→ℝ)(T:Finset ι):ℝ:=∑i∈T,a i
abbrev Masks (S:Finset ι):Type _ := ↥S.powerset
def wMask (S:Finset ι)(T:Masks S):ℝ:=permWeight S T.val
def zMask (S:Finset ι)(a:ι→ℝ)(T:Masks S):ℝ:=total a T.val

def mirror (S:Finset ι):Masks S≃Masks S where
  toFun T:=⟨S \ T.val,mem_powerset.mpr sdiff_subset⟩
  invFun T:=⟨S \ T.val,mem_powerset.mpr sdiff_subset⟩
  left_inv T:=Subtype.ext (Finset.sdiff_sdiff_eq_self (mem_powerset.mp T.property))
  right_inv T:=Subtype.ext (Finset.sdiff_sdiff_eq_self (mem_powerset.mp T.property))

theorem mask_total (S:Finset ι):∑T:Masks S,wMask S T=1:=by
  simp_rw [wMask]
  rw [Finset.sum_coe_sort]
  exact permWeight_total S

theorem mask_nonneg (S:Finset ι)(T:Masks S):0≤wMask S T:=
  (betaWeight_pos _ _).le

theorem mirror_weight (S:Finset ι)(T:Masks S):wMask S (mirror S T)=wMask S T:=by
  have E:T.val.card≤S.card:=card_le_card (mem_powerset.mp T.property)
  change betaWeight (S \ T.val).card (S.card-(S \ T.val).card)=betaWeight T.val.card (S.card-T.val.card)
  rw [card_sdiff (mem_powerset.mp T.property),show S.card-(S.card-T.val.card)=T.val.card by omega,betaWeight_symm]

theorem mirror_value (S:Finset ι)(a:ι→ℝ)(T:Masks S):
    zMask S a (mirror S T)=total a S-zMask S a T:=by
  change (∑i∈S \ T.val,a i)=(∑i∈S,a i)-(∑i∈T.val,a i)
  have E:=sum_sdiff (f:=a) (mem_powerset.mp T.property)
  linarith only [E]

theorem mask_mean (S:Finset ι)(a:ι→ℝ):avg (wMask S) (zMask S a)=total a S/2:=by
  have E:avg (wMask S) (zMask S a)=avg (wMask S) (fun T=>total a S-zMask S a T):=by
    unfold avg
    rw [←(mirror S).sum_comp (fun T=>wMask S T*zMask S a T)]
    apply sum_congr rfl
    intro T _
    rw [mirror_weight,mirror_value]
  rw [avg_sub,avg_const _ (mask_total S)] at E
  linarith only [E]

theorem total_nonneg (S:Finset ι)(a:ι→ℝ)(A:∀i∈S,0≤a i):0≤total a S:=
  sum_nonneg A

theorem mask_bounds (S:Finset ι)(a:ι→ℝ)(A:∀i∈S,0≤a i)(T:Masks S):
    0≤zMask S a T ∧ zMask S a T≤total a S:=by
  have hT:=mem_powerset.mp T.property
  have Z:0≤zMask S a T:=sum_nonneg (fun i hi=>A i (hT hi))
  have C:0≤zMask S a (mirror S T):=sum_nonneg (fun i hi=>A i (sdiff_subset hi))
  rw [mirror_value] at C
  exact ⟨Z,by linarith only [C]⟩

theorem mask_conditional_bound (S:Finset ι)(a:ι→ℝ)(A:∀i∈S,0≤a i)
    (u v:ℝ)(u0:0≤u)(uv:u≤v):
    2*gap (wMask S) (zMask S a) (total a S) u v≤strongTent (total a S) (v-u) v:=by
  exact conditional_strong_tent _ _ _ _ _ (total_nonneg S a A) u0 uv
    (mask_total S) (mask_nonneg S) (fun T=>(mask_bounds S a A T).1)
    (fun T=>(mask_bounds S a A T).2) (mask_mean S a) (mirror S)
    (mirror_weight S) (mirror_value S a)

/-- First lower sure stage introduces no Jensen discrepancy: all continuation
values after the higher sure stage are already at least the higher value. -/
theorem mask_gap_low_first (S:Finset ι)(a:ι→ℝ)(A:∀i∈S,0≤a i)
    (u v:ℝ)(uv:u≤v):
    gap (wMask S) (zMask S a) (total a S) v u=0:=by
  have P(T:Masks S):v≤stage (total a S) v (zMask S a) T:=by
    unfold stage pos
    linarith only [(mask_bounds S a A T).2,le_max_left (v-zMask S a T) 0]
  have B:=avg_mono (wMask S) (fun _=>v) (stage (total a S) v (zMask S a)) (mask_nonneg S) P
  rw [avg_const _ (mask_total S)] at B
  unfold gap
  simp_rw [max_eq_right (uv.trans (P _))]
  rw [max_eq_right (uv.trans B),sub_self]

theorem mask_large_continuation (S:Finset ι)(a:ι→ℝ)(v:ℝ):
    v+total a S/2≤avg (wMask S) (stage (total a S) v (zMask S a)):=by
  have P(T:Masks S):total a S+v-zMask S a T≤stage (total a S) v (zMask S a) T:=by
    unfold stage pos
    linarith only [le_max_left (v-zMask S a T) 0]
  have B:=avg_mono (wMask S) _ _ (mask_nonneg S) P
  rw [avg_sub,avg_const _ (mask_total S),mask_mean] at B
  linarith only [B]

#print axioms mask_mean
#print axioms mask_conditional_bound
#print axioms mask_gap_low_first
#print axioms mask_large_continuation
end
end MathProofs.TwoSureAffineEnvelope
