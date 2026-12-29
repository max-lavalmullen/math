import MathProofs.CorrelationGapTwoSureAffineBernoulliMesh
import MathProofs.CorrelationGapTwoSureAffineSubsetMirror
namespace MathProofs.TwoSureAffineEnvelope
open Finset MeasureTheory intervalIntegral Set
open scoped Interval
noncomputable section
set_option maxHeartbeats 0
variable {ι:Type*} [DecidableEq ι]

theorem total_toList (a:ι→ℝ)(S:Finset ι):(S.toList.map a).sum=total a S:=by
  induction S using Finset.induction_on with
  | empty=>simp [total]
  | @insert i S hi ih=>
    have P:((insert i S).toList.map a).Perm (a i::S.toList.map a):=(Finset.toList_insert hi).map a
    rw [P.sum_eq,List.sum_cons,ih]
    simp [total,sum_insert hi]

theorem subAvg_mesh_test (S:Finset ι)(a:ι→ℝ)(p e:ℝ)(p0:0≤p)(p1:p≤1)(e0:0≤e)
    (A:∀i∈S,0≤a i ∧ a i≤e)(f:ℝ→ℝ)
    (L:∀x y, x∈Icc (0:ℝ) (total a S) → y∈Icc (0:ℝ) (total a S) → |f x-f y|≤|x-y|):
    |subAvg p S (fun T=>f (total a T))-f (p*total a S)|≤Real.sqrt (e*total a S)/2:=by
  have B:∀x∈S.toList.map a,0≤x ∧ x≤e:=by
    intro x hx
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx
    exact A i (by simpa using hi)
  have M:=bern_mesh_test (S.toList.map a) p e p0 p1 e0 B f (by simpa only [total_toList] using L)
  rw [total_toList] at M
  have E:subAvg p S (fun T=>f (total a T))=bernAvg p (S.toList.map a) f:=subAvg_sum p S a f
  rwa [E]

theorem integral_abs_bound (f g:ℝ→ℝ)(E:ℝ)(F:Continuous f)(G:Continuous g)
    (H:∀x∈Icc (0:ℝ) 1, |f x-g x|≤E):
    |(∫ x in (0:ℝ)..1,f x)-(∫ x in (0:ℝ)..1,g x)|≤E:=by
  have A:(∫ x in (0:ℝ)..1,g x-E)≤∫ x in (0:ℝ)..1,f x:=intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1)
    ((G.sub (continuous_const : Continuous (fun _:ℝ=>E))).intervalIntegrable 0 1) (F.intervalIntegrable 0 1)
    (fun x hx=>by linarith only [(abs_le.mp (H x hx)).1] :
      ∀x∈Icc (0:ℝ) 1,g x-E≤f x)
  have B:(∫ x in (0:ℝ)..1,f x)≤∫ x in (0:ℝ)..1,g x+E:=intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1)
    (F.intervalIntegrable 0 1) ((G.add (continuous_const : Continuous (fun _:ℝ=>E))).intervalIntegrable 0 1)
    (fun x hx=>by linarith only [(abs_le.mp (H x hx)).2] :
      ∀x∈Icc (0:ℝ) 1,f x≤g x+E)
  rw [intervalIntegral.integral_sub (G.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1),intervalIntegral.integral_const] at A
  rw [intervalIntegral.integral_add (G.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1),intervalIntegral.integral_const] at B
  simp only [sub_zero,one_smul] at A B
  exact abs_le.mpr ⟨by linarith only [A],by linarith only [B]⟩

theorem inner_subset_mesh (S:Finset ι)(a:ι→ℝ)(e:ℝ)(e0:0≤e)
    (A:∀i∈S,0≤a i ∧ a i≤e)(f:ℝ→ℝ)(F:Continuous f)
    (L:∀x y, x∈Icc (0:ℝ) (total a S) → y∈Icc (0:ℝ) (total a S) → |f x-f y|≤|x-y|):
    |(∑T∈S.powerset,permWeight S T*f (total a T))-
      (∫ p in (0:ℝ)..1,f (p*total a S))|≤Real.sqrt (e*total a S)/2:=by
  have FC:Continuous (fun p:ℝ=>subAvg p S (fun T=>f (total a T))):=by
    have E:(fun p:ℝ=>subAvg p S (fun T=>f (total a T)))=
        (fun p=>bernAvg p (S.toList.map a) f):=by funext p;exact subAvg_sum p S a f
    rw [E]
    exact bern_cont _ _
  have GC:Continuous (fun p:ℝ=>f (p*total a S)):=F.comp (by fun_prop)
  have C:=integral_abs_bound _ _ (Real.sqrt (e*total a S)/2) FC GC
    (fun p hp=>subAvg_mesh_test S a p e hp.1 hp.2 e0 A f L)
  rwa [subAvg_integral] at C

#print axioms total_toList
#print axioms subAvg_mesh_test
#print axioms integral_abs_bound
#print axioms inner_subset_mesh
end
end MathProofs.TwoSureAffineEnvelope
