import MathProofs.CorrelationGapTwoSureAffineContinuumInner
namespace MathProofs.TwoSureAffineEnvelope
open Finset MeasureTheory intervalIntegral Set
open scoped Interval
noncomputable section
set_option maxHeartbeats 0
variable {ι:Type*} [DecidableEq ι]

theorem weighted_integral_abs_bound (f g:ℝ→ℝ)(E:ℝ)(F:Continuous f)(G:Continuous g)
    (H:∀x∈Icc (0:ℝ) 1,|f x-g x| ≤ E):
    |(∫ x in (0:ℝ)..1,x*f x)-(∫ x in (0:ℝ)..1,x*g x)| ≤ E/2:=by
  have CF:Continuous (fun x:ℝ=>x*f x):=continuous_id.mul F
  have CG:Continuous (fun x:ℝ=>x*g x):=continuous_id.mul G
  have CE:Continuous (fun x:ℝ=>x*E):=continuous_id.mul continuous_const
  have A:(∫ x in (0:ℝ)..1,x*g x-x*E) ≤ ∫ x in (0:ℝ)..1,x*f x:=
    intervalIntegral.integral_mono_on (by norm_num) ((CG.sub CE).intervalIntegrable 0 1)
      (CF.intervalIntegrable 0 1) (fun x hx=>by
        have M:=mul_le_mul_of_nonneg_left (abs_le.mp (H x hx)).1 hx.1
        linarith only [M])
  have B:(∫ x in (0:ℝ)..1,x*f x) ≤ ∫ x in (0:ℝ)..1,x*g x+x*E:=
    intervalIntegral.integral_mono_on (by norm_num) (CF.intervalIntegrable 0 1)
      ((CG.add CE).intervalIntegrable 0 1) (fun x hx=>by
        have M:=mul_le_mul_of_nonneg_left (abs_le.mp (H x hx)).2 hx.1
        linarith only [M])
  rw [intervalIntegral.integral_sub (CG.intervalIntegrable 0 1) (CE.intervalIntegrable 0 1),
    intervalIntegral.integral_mul_const,integral_id] at A
  rw [intervalIntegral.integral_add (CG.intervalIntegrable 0 1) (CE.intervalIntegrable 0 1),
    intervalIntegral.integral_mul_const,integral_id] at B
  norm_num at A B
  exact abs_le.mpr ⟨by linarith only [A],by linarith only [B]⟩

theorem outer_subset_mesh (S:Finset ι)(a:ι→ℝ)(e:ℝ)(e0:0 ≤ e)
    (A:∀i∈S,0 ≤ a i ∧ a i ≤ e)(f:ℝ→ℝ)(F:Continuous f)
    (L:∀x y, x∈Icc (0:ℝ) (total a S) → y∈Icc (0:ℝ) (total a S) → |f x-f y| ≤ |x-y|):
    |(∑T∈S.powerset,outerWeight S T*f (total a T))-
      (∫ p in (0:ℝ)..1,p*f (p*total a S))| ≤ Real.sqrt (e*total a S)/4:=by
  have FC:Continuous (fun p:ℝ=>subAvg p S (fun T=>f (total a T))):=by
    have E:(fun p:ℝ=>subAvg p S (fun T=>f (total a T)))=
        (fun p=>bernAvg p (S.toList.map a) f):=by funext p;exact subAvg_sum p S a f
    rw [E]
    exact bern_cont _ _
  have GC:Continuous (fun p:ℝ=>f (p*total a S)):=F.comp (by fun_prop)
  have C:=weighted_integral_abs_bound _ _ (Real.sqrt (e*total a S)/2) FC GC
    (fun p hp=>subAvg_mesh_test S a p e hp.1 hp.2 e0 A f L)
  have E:=subAvg_outer_integral S (fun T=>f (total a T))
  have E1:(fun p:ℝ=>2*p*subAvg p S (fun T=>f (total a T)))=
      (fun p=>2*(p*subAvg p S (fun T=>f (total a T)))):=by funext p;ring
  rw [E1,intervalIntegral.integral_const_mul] at E
  have E2:(∑T∈S.powerset,2*outerWeight S T*f (total a T))=
      2*∑T∈S.powerset,outerWeight S T*f (total a T):=by
    rw [mul_sum]
    apply sum_congr rfl
    intro T _
    ring
  rw [E2] at E
  have X:(∫ p in (0:ℝ)..1,p*subAvg p S (fun T=>f (total a T)))=
      ∑T∈S.powerset,outerWeight S T*f (total a T):=by linarith only [E]
  rw [X] at C
  convert C using 1 <;> ring

theorem outer_inner_mesh (S:Finset ι)(a:ι→ℝ)(e:ℝ)(e0:0 ≤ e)
    (A:∀i∈S,0 ≤ a i ∧ a i ≤ e)(K:Finset ι→ℝ)(f:ℝ→ℝ)
    (H:∀T ⊆ S,|K T-f (total a T)| ≤ Real.sqrt (e*total a T)/2):
    |(∑T∈S.powerset,outerWeight S T*K T)-
      (∑T∈S.powerset,outerWeight S T*f (total a T))| ≤ Real.sqrt (e*total a S)/4:=by
  let E:=Real.sqrt (e*total a S)/2
  have B:∀T∈S.powerset,|K T-f (total a T)| ≤ E:=by
    intro T hT
    apply (H T (mem_powerset.mp hT)).trans
    unfold E
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ e0
    exact (mask_bounds S a (fun i hi=>(A i hi).1) ⟨T,hT⟩).2
  have X:∑T∈S.powerset,outerWeight S T*(K T-f (total a T)) ≤ 
      ∑T∈S.powerset,outerWeight S T*E:=by
    apply sum_le_sum
    intro T hT
    exact mul_le_mul_of_nonneg_left (abs_le.mp (B T hT)).2 (outerWeight_nonneg S T)
  have Y:∑T∈S.powerset,outerWeight S T*(-E) ≤ 
      ∑T∈S.powerset,outerWeight S T*(K T-f (total a T)):=by
    apply sum_le_sum
    intro T hT
    exact mul_le_mul_of_nonneg_left (abs_le.mp (B T hT)).1 (outerWeight_nonneg S T)
  simp_rw [mul_sub] at X Y
  rw [sum_sub_distrib,←sum_mul,outerWeight_half] at X
  rw [sum_sub_distrib,←sum_mul,outerWeight_half] at Y
  unfold E at X Y
  exact abs_le.mpr ⟨by linarith only [Y],by linarith only [X]⟩

theorem panel_direction_mesh (S:Finset ι)(a:ι→ℝ)(e:ℝ)(e0:0 ≤ e)
    (A:∀i∈S,0 ≤ a i ∧ a i ≤ e)(K:Finset ι→ℝ)(f:ℝ→ℝ)(F:Continuous f)
    (H:∀T ⊆ S,|K T-f (total a T)| ≤ Real.sqrt (e*total a T)/2)
    (L:∀x y, x∈Icc (0:ℝ) (total a S) → y∈Icc (0:ℝ) (total a S) → |f x-f y| ≤ |x-y|):
    |(∑T∈S.powerset,outerWeight S T*K T)-
      (∫ p in (0:ℝ)..1,p*f (p*total a S))| ≤ Real.sqrt (e*total a S)/2:=by
  have X:=outer_inner_mesh S a e e0 A K f H
  have Y:=outer_subset_mesh S a e e0 A f F L
  have Z:=abs_sub_le (∑T∈S.powerset,outerWeight S T*K T)
      (∑T∈S.powerset,outerWeight S T*f (total a T))
      (∫ p in (0:ℝ)..1,p*f (p*total a S))
  linarith only [X,Y,Z]

theorem hidden_direction_mesh (S:Finset ι)(a:ι→ℝ)(e q v:ℝ)(e0:0 ≤ e)
    (A:∀i∈S,0 ≤ a i ∧ a i ≤ e):
    |(∑T∈S.powerset,outerWeight S T*hiddenOuter T a q v)-
      (∫ p in (0:ℝ)..1,p*contHidden (p*total a S) q v)| ≤ Real.sqrt (e*total a S)/2:=
  panel_direction_mesh S a e e0 A (fun T=>hiddenOuter T a q v) (fun r=>contHidden r q v)
    (contHidden_cont q v) (fun T hT=>hidden_inner_mesh T a e q v e0 (fun i hi=>A i (hT hi)))
    (fun x y _ _=>contHidden_lip x y q v)

theorem revealed_direction_mesh (S:Finset ι)(a:ι→ℝ)(e q v:ℝ)(e0:0 ≤ e)
    (A:∀i∈S,0 ≤ a i ∧ a i ≤ e):
    |(∑T∈S.powerset,outerWeight S T*revealedOuter T a q v)-
      (∫ p in (0:ℝ)..1,p*contRevealed (p*total a S) q v)| ≤ Real.sqrt (e*total a S)/2:=
  panel_direction_mesh S a e e0 A (fun T=>revealedOuter T a q v) (fun r=>contRevealed r q v)
    (contRevealed_cont q v) (fun T hT=>revealed_inner_mesh T a e q v e0 (fun i hi=>A i (hT hi)))
    (fun x y _ _=>contRevealed_lip x y q v)

#print axioms weighted_integral_abs_bound
#print axioms outer_subset_mesh
#print axioms outer_inner_mesh
#print axioms hidden_direction_mesh
#print axioms revealed_direction_mesh
end
end MathProofs.TwoSureAffineEnvelope
