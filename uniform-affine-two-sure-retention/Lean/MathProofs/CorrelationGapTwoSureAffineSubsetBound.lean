import MathProofs.CorrelationGapTwoSureAffineSubsetMirror
import MathProofs.CorrelationGapTwoSureAffineStrongOutside
namespace MathProofs.TwoSureAffineEnvelope
open Finset MeasureTheory intervalIntegral Set
open scoped Interval
noncomputable section
set_option maxHeartbeats 0

variable {ι:Type*} [DecidableEq ι]

def hiddenOuter (T:Finset ι)(a:ι→ℝ)(q r:ℝ):ℝ:=
  max q (avg (wMask T) (stage (total a T) r (zMask T a)))
def revealedOuter (T:Finset ι)(a:ι→ℝ)(q r:ℝ):ℝ:=
  avg (wMask T) (fun U=>max q (stage (total a T) r (zMask T a) U))

def subsetHidden (S:Finset ι)(a:ι→ℝ)(u v:ℝ):ℝ:=
  total a S/3+∑T∈S.powerset,outerWeight S T*(hiddenOuter T a u v+hiddenOuter T a v u)
def subsetRevealed (S:Finset ι)(a:ι→ℝ)(u v:ℝ):ℝ:=
  total a S/3+∑T∈S.powerset,outerWeight S T*(revealedOuter T a u v+revealedOuter T a v u)

theorem outerWeight_nonneg (S T:Finset ι):0≤outerWeight S T:=(betaWeight_pos _ _).le

theorem outerWeight_half (S:Finset ι):∑T∈S.powerset,outerWeight S T=1/2:=by
  have E:=outerWeight_total S
  rw [←mul_sum] at E
  linarith only [E]

theorem outerWeight_mean (S:Finset ι)(a:ι→ℝ):
    ∑T∈S.powerset,outerWeight S T*total a T=total a S/3:=by
  have E:=subAvg_outer_integral S (total a)
  have H (p:ℝ):subAvg p S (total a)=p*total a S:=by
    change subAvg p S (fun T=>id (∑i∈T,a i))=_
    rw [subAvg_sum p S a id]
    have B:=bern_affine (S.toList.map a) p 1 0
    simpa [id,total] using B
  simp_rw [H] at E
  have F:(fun p:ℝ=>2*p*(p*total a S))=(fun p=>total a S*(2*p^2)):=by funext p;ring
  rw [F,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_pow] at E
  have G:(∑T∈S.powerset,2*outerWeight S T*total a T)=
      2*∑T∈S.powerset,outerWeight S T*total a T:=by simp_rw [mul_assoc];rw [←mul_sum]
  rw [G] at E
  norm_num at E
  linarith only [E]

theorem subsetHidden_lower (S:Finset ι)(a:ι→ℝ)(u v:ℝ):
    v+total a S/2≤subsetHidden S a u v:=by
  have B:∑T∈S.powerset,outerWeight S T*(2*v+total a T/2)≤
      ∑T∈S.powerset,outerWeight S T*(hiddenOuter T a u v+hiddenOuter T a v u):=by
    apply sum_le_sum
    intro T _
    apply mul_le_mul_of_nonneg_left _ (outerWeight_nonneg S T)
    unfold hiddenOuter
    have H:=mask_large_continuation T a v
    linarith only [H,le_max_right u (avg (wMask T) (stage (total a T) v (zMask T a))),
      le_max_left v (avg (wMask T) (stage (total a T) u (zMask T a)))]
  have E:∑T∈S.powerset,outerWeight S T*(2*v+total a T/2)=v+total a S/6:=by
    calc
      _ = ∑T∈S.powerset,((2*v)*outerWeight S T+(outerWeight S T*total a T)/2) :=by
        apply sum_congr rfl
        intro T _
        ring
      _ = _ :=by
        rw [sum_add_distrib,←mul_sum,←sum_div,outerWeight_half,outerWeight_mean]
        ring
  rw [E] at B
  unfold subsetHidden
  linarith only [B]

theorem subset_gap (S:Finset ι)(a:ι→ℝ)(A:∀i∈S,0≤a i)(u v:ℝ)(uv:u≤v):
    subsetRevealed S a u v-subsetHidden S a u v=
      ∑T∈S.powerset,outerWeight S T*gap (wMask T) (zMask T a) (total a T) u v:=by
  unfold subsetRevealed subsetHidden
  rw [add_sub_add_left_eq_sub,←sum_sub_distrib]
  apply sum_congr rfl
  intro T hT
  have X:=mask_gap_low_first T a (fun i hi=>A i (mem_powerset.mp hT hi)) u v uv
  unfold gap at X ⊢
  unfold hiddenOuter revealedOuter
  have ZX:=congrArg (fun z:ℝ=>outerWeight S T*z) X
  simp only [mul_zero] at ZX
  linarith only [ZX]

theorem subsetRevealed_ge_hidden (S:Finset ι)(a:ι→ℝ)(u v:ℝ):
    subsetHidden S a u v≤subsetRevealed S a u v:=by
  have J(T:Finset ι)(q r:ℝ):hiddenOuter T a q r≤revealedOuter T a q r:=by
    apply max_le
    · have X:=avg_mono (wMask T) (fun _=>q) _ (mask_nonneg T)
        (fun U=>le_max_left q (stage (total a T) r (zMask T a) U))
      rw [avg_const _ (mask_total T)] at X
      exact X
    · apply avg_mono _ _ _ (mask_nonneg T)
      intro U
      exact le_max_right _ _
  unfold subsetHidden subsetRevealed
  apply add_le_add_left
  apply sum_le_sum
  intro T _
  exact mul_le_mul_of_nonneg_left (add_le_add (J T u v) (J T v u)) (outerWeight_nonneg S T)

/-- Retention theorem for the exact factorial-weight conditional payoff
formula. The remaining transport is the labelled-order combinatorial count. -/
theorem subset_retention (K:BoxBound ⟨0,1,0,3/2⟩)
    (S:Finset ι)(a:ι→ℝ)(A:∀i∈S,0≤a i)(N:total a S=1)
    (u v:ℝ)(u0:0≤u)(uv:u≤v):
    (4000/4173:ℝ)<subsetHidden S a u v/subsetRevealed S a u v:=by
  let f:ℝ→ℝ:=fun r=>strongTent r (v-u) v
  let G:ℝ:=∫ p in (0:ℝ)..1,2*p*bernAvg p (S.toList.map a) f
  have E:=subAvg_outer_integral S (fun T=>f (total a T))
  simp_rw [total,subAvg_sum] at E
  have E0:G=4*∑T∈S.powerset,(outerWeight S T*f (total a T)/2):=by
    change (∫ p in (0:ℝ)..1,2*p*bernAvg p (S.toList.map a) f)=_
    rw [E,mul_sum]
    apply sum_congr rfl
    intro T _
    unfold total
    ring
  have B:subsetRevealed S a u v-subsetHidden S a u v≤G/4:=by
    rw [subset_gap S a A u v uv]
    have C:∑T∈S.powerset,outerWeight S T*gap (wMask T) (zMask T a) (total a T) u v≤
        ∑T∈S.powerset,outerWeight S T*f (total a T)/2:=by
      apply sum_le_sum
      intro T hT
      have P:=mask_conditional_bound T a (fun i hi=>A i (mem_powerset.mp hT hi)) u v u0 uv
      have Q:=mul_le_mul_of_nonneg_left P (outerWeight_nonneg S T)
      unfold f
      linarith only [Q]
    linarith only [C,E0]
  have Al:∀x∈S.toList.map a,0≤x:=by
    intro x hx
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx
    exact A i (mem_toList.mp hi)
  have NL:(S.toList.map a).sum=1:=by simpa [total] using N
  have G0:G<(173/1000:ℝ)*(1/2+v):=
    strong_all K _ Al NL (v-u) v (by linarith) (by linarith)
  have H:=subsetHidden_lower S a u v
  rw [N] at H
  have R:=subsetRevealed_ge_hidden S a u v
  have R0:0<subsetRevealed S a u v:=by linarith only [H,R,u0,uv]
  exact improved_ratio _ _ v G (u0.trans uv) (by linarith only [H]) B G0 R0

#print axioms subsetHidden_lower
#print axioms subset_gap
#print axioms subset_retention
end
end MathProofs.TwoSureAffineEnvelope
