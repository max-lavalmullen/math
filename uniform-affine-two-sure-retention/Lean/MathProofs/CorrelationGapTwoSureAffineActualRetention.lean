import MathProofs.CorrelationGapTwoSureAffineActualRecurrence
namespace MathProofs.TwoSureAffineEnvelope
open Finset
noncomputable section
set_option maxHeartbeats 0

variable {ι:Type*} [DecidableEq ι]

theorem total_scale (S:Finset ι)(a:ι→ℝ)(c:ℝ):
    total (fun i=>c*a i) S=c*total a S:=by
  simp [total,mul_sum]

theorem stage_scale (S:Finset ι)(a:ι→ℝ)(c q:ℝ)(c0:0≤c):
    stage (total (fun i=>c*a i) S) (c*q) (zMask S (fun i=>c*a i))=
      fun T=>c*stage (total a S) q (zMask S a) T:=by
  funext T
  simp only [stage,zMask,total_scale,pos]
  rw [←mul_sub,←mul_zero c,←mul_max_of_nonneg _ _ c0]
  ring

theorem avg_stage_scale (S:Finset ι)(a:ι→ℝ)(c q:ℝ)(c0:0≤c):
    avg (wMask S) (stage (total (fun i=>c*a i) S) (c*q) (zMask S (fun i=>c*a i)))=
      c*avg (wMask S) (stage (total a S) q (zMask S a)):=by
  rw [stage_scale S a c q c0,avg_scale]

theorem hiddenOuter_scale (S:Finset ι)(a:ι→ℝ)(c q r:ℝ)(c0:0≤c):
    hiddenOuter S (fun i=>c*a i) (c*q) (c*r)=c*hiddenOuter S a q r:=by
  unfold hiddenOuter
  rw [avg_stage_scale S a c r c0,←mul_max_of_nonneg _ _ c0]

theorem revealedOuter_scale (S:Finset ι)(a:ι→ℝ)(c q r:ℝ)(c0:0≤c):
    revealedOuter S (fun i=>c*a i) (c*q) (c*r)=c*revealedOuter S a q r:=by
  unfold revealedOuter
  rw [stage_scale S a c r c0]
  simp_rw [←mul_max_of_nonneg _ _ c0]
  rw [avg_scale]

theorem subsetHidden_scale (S:Finset ι)(a:ι→ℝ)(c u v:ℝ)(c0:0≤c):
    subsetHidden S (fun i=>c*a i) (c*u) (c*v)=c*subsetHidden S a u v:=by
  unfold subsetHidden
  simp_rw [total_scale,hiddenOuter_scale _ _ _ _ _ c0]
  rw [mul_add,mul_sum]
  congr 1
  · ring
  · apply sum_congr rfl
    intro T _
    ring

theorem subsetRevealed_scale (S:Finset ι)(a:ι→ℝ)(c u v:ℝ)(c0:0≤c):
    subsetRevealed S (fun i=>c*a i) (c*u) (c*v)=c*subsetRevealed S a u v:=by
  unfold subsetRevealed
  simp_rw [total_scale,revealedOuter_scale _ _ _ _ _ c0]
  rw [mul_add,mul_sum]
  congr 1
  · ring
  · apply sum_congr rfl
    intro T _
    ring

theorem subset_retention_positive (K:BoxBound ⟨0,1,0,3/2⟩)
    (S:Finset ι)(a:ι→ℝ)(A:∀i∈S,0≤a i)(N:0<total a S)
    (u v:ℝ)(u0:0≤u)(uv:u≤v):
    (4000/4173:ℝ)<subsetHidden S a u v/subsetRevealed S a u v:=by
  let c:ℝ:=(total a S)⁻¹
  have C:0<c:=inv_pos.mpr N
  have E:total (fun i=>c*a i) S=1:=by rw [total_scale];exact inv_mul_cancel₀ (ne_of_gt N)
  have B:=subset_retention K S (fun i=>c*a i) (fun i hi=>mul_nonneg C.le (A i hi)) E
    (c*u) (c*v) (mul_nonneg C.le u0) (mul_le_mul_of_nonneg_left uv C.le)
  rw [subsetHidden_scale S a c u v C.le,subsetRevealed_scale S a c u v C.le] at B
  rwa [mul_div_mul_left _ _ (ne_of_gt C)] at B

theorem actual_retention_positive (K:BoxBound ⟨0,1,0,3/2⟩)
    (a:ι→ℝ)(u v:ℝ)(u0:0≤u)(uv:u≤v)
    (M:Finset ι→ℝ→ℝ)(H R:Finset ι→ℝ)
    (HM:∀S q,((S.card:ℝ)+1)*M S q=max q (total a S)+∑i∈S,(a i+M (S.erase i) q))
    (HH:∀S,((S.card:ℝ)+2)*H S=max u (M S v)+max v (M S u)+∑i∈S,(a i+H (S.erase i)))
    (HR:∀S,((S.card:ℝ)+2)*R S=revealedOuter S a u v+revealedOuter S a v u+∑i∈S,(a i+R (S.erase i)))
    (S:Finset ι)(A:∀i∈S,0≤a i)(N:0<total a S):
    (4000/4173:ℝ)<H S/R S:=by
  obtain ⟨_,H0,R0⟩:=actual_recognition a u v M H R HM HH HR
  rw [H0,R0]
  exact subset_retention_positive K S a A N u v u0 uv

theorem subset_zero_affine (S:Finset ι)(a:ι→ℝ)(A:∀i∈S,0≤a i)
    (N:total a S=0)(u v:ℝ)(u0:0≤u)(uv:u≤v):
    subsetHidden S a u v=v ∧ subsetRevealed S a u v=v:=by
  have K(T:Finset ι)(hT:T∈S.powerset):
      ∀q r:ℝ,0≤r→hiddenOuter T a q r=max q r ∧ revealedOuter T a q r=max q r:=by
    intro q r r0
    have B:∀i∈T,0≤a i:=fun i hi=>A i (mem_powerset.mp hT hi)
    have E:total a T=0:=by
      have X:total a T≤total a S:=sum_le_sum_of_subset_of_nonneg (mem_powerset.mp hT)
        (fun i hi _=>A i hi)
      linarith only [X,N,total_nonneg T a B]
    have F:stage (total a T) r (zMask T a)=(fun _=>r):=by
      funext U
      have Z:zMask T a U=0:=by
        have J:=mask_bounds T a B U
        linarith only [J.1,J.2,E]
      simp [stage,E,Z,pos,max_eq_left r0]
    unfold hiddenOuter revealedOuter
    rw [F,avg_const _ (mask_total T),avg_const _ (mask_total T)]
    exact ⟨rfl,rfl⟩
  have V:0≤v:=u0.trans uv
  have EH:(∑T∈S.powerset,outerWeight S T*(hiddenOuter T a u v+hiddenOuter T a v u))=
      ∑T∈S.powerset,outerWeight S T*(2*v):=by
    apply sum_congr rfl
    intro T hT
    rw [(K T hT u v V).1,(K T hT v u u0).1,max_eq_right uv,max_eq_left uv]
    ring
  have ER:(∑T∈S.powerset,outerWeight S T*(revealedOuter T a u v+revealedOuter T a v u))=
      ∑T∈S.powerset,outerWeight S T*(2*v):=by
    apply sum_congr rfl
    intro T hT
    rw [(K T hT u v V).2,(K T hT v u u0).2,max_eq_right uv,max_eq_left uv]
    ring
  have E:(∑T∈S.powerset,outerWeight S T*(2*v))=v:=by
    rw [←sum_mul,outerWeight_half]
    ring
  exact ⟨by simp [subsetHidden,N,EH,E],by simp [subsetRevealed,N,ER,E]⟩

#print axioms subset_zero_affine

/-- The known-order expectation is itself characterized by a first-step
recurrence on all test functions. Thus this statement uses only the
primitive hidden and known finite-order semantics. -/
theorem labelled_order_retention (K:BoxBound ⟨0,1,0,3/2⟩)
    (a:ι→ℝ)(u v:ℝ)(u0:0≤u)(uv:u≤v)
    (M:Finset ι→ℝ→ℝ)(H R:Finset ι→ℝ)
    (V:Finset ι→ℝ→ℝ→(ℝ→ℝ)→ℝ)
    (HM:∀S q,((S.card:ℝ)+1)*M S q=max q (total a S)+∑i∈S,(a i+M (S.erase i) q))
    (HV:∀S q c f,((S.card:ℝ)+1)*V S q c f=
      f (c+max q (total a S))+∑i∈S,V (S.erase i) q (c+a i) f)
    (HH:∀S,((S.card:ℝ)+2)*H S=max u (M S v)+max v (M S u)+∑i∈S,(a i+H (S.erase i)))
    (HR:∀S,((S.card:ℝ)+2)*R S=
      V S v 0 (fun x=>max u x)+V S u 0 (fun x=>max v x)+∑i∈S,(a i+R (S.erase i)))
    (S:Finset ι)(A:∀i∈S,0≤a i)(N:0<total a S):
    (4000/4173:ℝ)<H S/R S:=by
  have E (T:Finset ι)(q r:ℝ):V T r 0 (fun x=>max q x)=revealedOuter T a q r:=by
    have X:=oneKnown_unique a r (fun x=>max q x) (fun U c=>V U r c (fun x=>max q x))
      (fun U c=>HV U r c (fun x=>max q x)) T 0
    exact X.trans (oneKnown_revealedOuter T a q r)
  apply actual_retention_positive K a u v u0 uv M H R HM HH _ S A N
  intro T
  simpa only [E] using HR T

#print axioms labelled_order_retention
#print axioms subset_retention_positive
#print axioms actual_retention_positive
end
end MathProofs.TwoSureAffineEnvelope
