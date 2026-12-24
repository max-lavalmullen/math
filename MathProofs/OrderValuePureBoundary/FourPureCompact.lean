import MathProofs.OrderValuePureBoundary.FourPureBoundary
import MathProofs.OrderValueHorizonClosure
namespace OrderValue
namespace TwoEscapedTwoSure
open Finset Set
noncomputable section

theorem pure4_actual_sharp :
    let e:Fin 4→Bool:=![true,true,false,false]
    let a:Fin 4→ℝ:=![0,1,1,3/2]
    hiddenOrder (fun i=>pureStage (e i) (a i))=2 ∧
    revealedOrder (fun i=>pureStage (e i) (a i))=25/12:=by
  dsimp only
  rw [four_hidden_bridge,four_revealed_bridge]
  simpa [pureStage_true,pureStage_false] using affine_two_sure_sharp

theorem horizonSize_four_two:2≤horizonSize 4:=by decide

def pureData (e:Fin 4→Bool)(a:Fin 4→ℝ):HorizonMomentData 4 (horizonSize 4):=
  (fun _ j=>if j.val=0 then 1 else 0,
   fun i j=>if j.val=(if e i then 1 else 0) then a i else 0,0)

theorem pureData_admissible (e:Fin 4→Bool)(a:Fin 4→ℝ)(a0:∀ i,0≤a i):
    pureData e a∈freeAdmissible a:=by
  refine ⟨?_,?_⟩
  · unfold freeBox momBox
    refine ⟨?_,?_,?_⟩
    · intro i hi j hj
      change 0≤(if j.val=0 then (1:ℝ) else 0) ∧ (if j.val=0 then (1:ℝ) else 0)≤1
      split_ifs <;> norm_num
    · intro i hi j hj
      change 0≤(if j.val=(if e i then 1 else 0) then a i else 0) ∧ (if j.val=(if e i then 1 else 0) then a i else 0)≤a i
      split_ifs <;> simp [a0 i]
    · intro i hi j hj
      simp [pureData]
  · apply mem_iInter.mpr
    intro i
    have H:horizonSize 4>1:=by have:=horizonSize_four_two;omega
    have E0:∑ j:Fin (horizonSize 4),(if j.val=0 then (1:ℝ) else 0)=1:=by
      rw [Finset.sum_eq_single (⟨0,by omega⟩:Fin (horizonSize 4))]
      · simp
      · intro j hj hn;have J:j.val≠0:=by intro ee;apply hn;exact Fin.ext ee
        simp [J]
      · simp
    have E1 (z:ℕ)(hz:z<horizonSize 4):∑ j:Fin (horizonSize 4),(if j.val=z then a i else 0)=a i:=by
      rw [Finset.sum_eq_single (⟨z,hz⟩:Fin (horizonSize 4))]
      · simp
      · intro j hj hn;have J:j.val≠z:=by intro ee;apply hn;exact Fin.ext ee
        simp [J]
      · simp
    change (∑ j:Fin (horizonSize 4),if j.val=0 then (1:ℝ) else 0)=1 ∧
      (∑ j:Fin (horizonSize 4),if j.val=(if e i then 1 else 0) then a i else 0)=a i
    exact ⟨E0,E1 _ (by split_ifs <;> omega)⟩

theorem pureData_stage (e:Fin 4→Bool)(a:Fin 4→ℝ)(a0:∀ i,0≤a i)(i:Fin 4)(t:ℝ)(ht:0≤t):
    momStage (pureData e a) i t=pureStage (e i) (a i) t:=by
  have H:horizonSize 4>1:=by have:=horizonSize_four_two;omega
  let j0:Fin (horizonSize 4):=⟨0,by omega⟩
  let j1:Fin (horizonSize 4):=⟨1,by omega⟩
  have j10:j1≠j0:=by intro E;have J:=congrArg Fin.val E;change (1:ℕ)=0 at J;omega
  have T:({j0,j1}:Finset (Fin (horizonSize 4)))⊆univ:=subset_univ _
  unfold momStage
  rw [←Finset.sum_subset T (fun j hj hnot=>by
    have z:j.val≠0:=by intro J;apply hnot;have E:j=j0:=Fin.ext J;simp [E]
    have o:j.val≠1:=by intro J;apply hnot;have E:j=j1:=Fin.ext J;simp [E]
    cases ei:e i <;> simp [pureData,ei,z,o])]
  rw [Finset.sum_insert (by simp [Ne.symm j10]),Finset.sum_singleton]
  cases ei:e i <;> simp [pureData,ei,j0,j1,pureStage,ht,a0 i] <;> ring

/-- Agreement on nonnegative continuation levels suffices for both values. -/
theorem hidden_nonnegative_congr {n:ℕ}(F G:Fin n→ℝ→ℝ)
    (fn:∀ i t,0≤t→0≤F i t)(eq:∀ i t,0≤t→G i t=F i t)
    (k:ℕ)(S:Finset (Fin n)):
    0≤hiddenStage F k S ∧ hiddenStage G k S=hiddenStage F k S:=by
  induction k generalizing S with
  | zero=>simp [hiddenStage]
  | succ k ih =>
    constructor
    · unfold hiddenStage
      exact div_nonneg (sum_nonneg fun i hi=>fn i _ (ih (S.erase i)).1) (Nat.cast_nonneg _)
    · unfold hiddenStage
      congr 1
      apply sum_congr rfl
      intro i hi
      rw [(ih (S.erase i)).2,eq i _ (ih (S.erase i)).1]

theorem revealed_nonnegative_congr {n:ℕ}(F G:Fin n→ℝ→ℝ)
    (fn:∀ i t,0≤t→0≤F i t)(eq:∀ i t,0≤t→G i t=F i t)(L:List (Fin n)):
    0≤revealedStage F L ∧ revealedStage G L=revealedStage F L:=by
  induction L with
  | nil=>simp [revealedStage]
  | cons i L ih=>
    rw [revealedStage,revealedStage,ih.2,eq i _ ih.1]
    exact ⟨fn i _ ih.1,rfl⟩

theorem pureData_values (e:Fin 4→Bool)(a:Fin 4→ℝ)(a0:∀ i,0≤a i):
    freeValues (pureData e a)=
      (hiddenOrder (fun i=>pureStage (e i) (a i)),revealedOrder (fun i=>pureStage (e i) (a i))) :=by
  let F:=fun i:Fin 4=>pureStage (e i) (a i)
  let G:=momStage (pureData e a)
  have fn:∀ i t,0≤t→0≤F i t:=fun i t ht=>pure_nonnegative (e i) (a i) (a0 i) t ht
  have eq:∀ i t,0≤t→G i t=F i t:=pureData_stage e a a0
  change (hiddenOrder G,revealedOrder G)=(hiddenOrder F,revealedOrder F)
  congr 1
  · exact (hidden_nonnegative_congr F G fn eq 4 univ).2
  · unfold revealedOrder
    congr 1
    congr 1
    apply List.map_congr_left
    intro L hi
    exact (revealed_nonnegative_congr F G fn eq L).2

theorem pureValues_in_closure (e:Fin 4→Bool)(a:Fin 4→ℝ)(a0:∀ i,0≤a i):
    (hiddenOrder (fun i=>pureStage (e i) (a i)),revealedOrder (fun i=>pureStage (e i) (a i)))∈closure (horizonPairs a):=by
  rw [horizonPairs_closure_eq]
  exact ⟨pureData e a,pureData_admissible e a a0,pureData_values e a a0⟩

#print axioms pure4_actual_sharp
#print axioms pureData_admissible
#print axioms pureData_stage
#print axioms pureData_values
#print axioms pureValues_in_closure
end
end TwoEscapedTwoSure
end OrderValue
