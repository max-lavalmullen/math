import MathProofs.CorrelationGapBlockCertificateBridge
import MathProofs.CorrelationGapBlockBinaryStability
import MathProofs.CorrelationGapBlockCountOne
namespace MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
noncomputable section

def SharpNearest (L:ℕ)(K:ℝ):Prop:=
  (∀q:Law (Ground 3 L),IsPI q (fun _=>1/3)→
    ∃q':Law (Ground 3 L),IsPI q' (fun _=>1/3)∧expect q' coverage=threeOpt L∧
      tvDistance (gridProb q) (gridProb q')≤K*(threeOpt L-expect q coverage)) ∧
  ∃q:Law (Ground 3 L),IsPI q (fun _=>1/3)∧0<threeOpt L-expect q coverage∧
    ∀q':Law (Ground 3 L),IsPI q' (fun _=>1/3)→expect q' coverage=threeOpt L→
      K*(threeOpt L-expect q coverage)≤tvDistance (gridProb q) (gridProb q')

theorem tv_nonneg {T:Type*}[Fintype T][DecidableEq T](p q:T→ℝ):0≤tvDistance p q:=by
  unfold tvDistance
  positivity
theorem tv_zero_of_nonpos {T:Type*}[Fintype T][DecidableEq T](p q:T→ℝ)(h:tvDistance p q≤0):p=q:=by
  funext x
  have H:|p x-q x|≤∑v,|p v-q v|:=by
    exact Finset.single_le_sum (fun i _=>abs_nonneg (p i-q i)) (Finset.mem_univ x)
  unfold tvDistance at h
  have E:|p x-q x|=0:=by linarith only [h,H,abs_nonneg (p x-q x)]
  exact sub_eq_zero.mp (abs_eq_zero.mp E)
theorem sharp_nearest_from_fixed {L:ℕ}(K:ℝ)(p:SortedGrid L→ℝ)
    (H:(∀q:Law (Ground 3 L),IsPI q (fun _=>1/3)→
        tvDistance (gridProb q) p≤K*(threeOpt L-expect q coverage)) ∧
      ∃q:Law (Ground 3 L),IsPI q (fun _=>1/3)∧0<threeOpt L-expect q coverage∧
        tvDistance (gridProb q) p=K*(threeOpt L-expect q coverage))
    (O:∃q:Law (Ground 3 L),IsPI q (fun _=>1/3)∧expect q coverage=threeOpt L∧gridProb q=p):
    SharpNearest L K:=by
  constructor
  · intro q hq
    obtain ⟨q',h',E,F⟩:=O
    refine ⟨q',h',E,?_⟩
    rw [F]
    exact H.1 q hq
  · obtain ⟨q,hq,G,D⟩:=H.2
    refine ⟨q,hq,G,?_⟩
    intro q' hq' E
    have B:=H.1 q' hq'
    rw [E,sub_self,mul_zero] at B
    rw [tv_zero_of_nonpos _ _ B, D]

theorem sharp_nearest_unique_constant {L:ℕ}{K J:ℝ}(HK:SharpNearest L K)(HJ:SharpNearest L J):K=J:=by
  have A:K≤J:=by
    obtain ⟨q,hq,G,H⟩:=HK.2
    obtain ⟨q',hq',O,D⟩:=HJ.1 q hq
    exact le_of_mul_le_mul_right (le_trans (H q' hq' O) D) G
  have B:J≤K:=by
    obtain ⟨q,hq,G,H⟩:=HJ.2
    obtain ⟨q',hq',O,D⟩:=HK.1 q hq
    exact le_of_mul_le_mul_right (le_trans (H q' hq' O) D) G
  exact le_antisymm A B
#print axioms sharp_nearest_from_fixed
#print axioms sharp_nearest_unique_constant
end
end MathProofs.CorrelationGapBlockGridReduction

namespace MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
noncomputable section

def binaryGrid (i:Fin 4):SortedGrid 1:=
  tripleToGrid (binaryTypes i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
theorem binaryGrid_bij:Function.Bijective binaryGrid:=by
  constructor
  · intro i j h
    exact binaryTypes_inj (congrArg toTriple h)
  · intro x
    have H:=toTriple_le x
    have S:=toTriple_sorted x
    have E:∃u:Fin 4,binaryTypes u=toTriple x:=by
      generalize h:toTriple x=v at H S ⊢
      rcases v with ⟨a,b,c⟩
      rcases H with ⟨A,B,C⟩
      rcases S with ⟨D,E⟩
      interval_cases a <;> interval_cases b <;> interval_cases c
      all_goals first | omega | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ | exact ⟨3,by decide⟩
    obtain ⟨u,hu⟩:=E
    exact ⟨u,(toTriple_injective 1) hu⟩
def binaryEquiv:Fin 4≃SortedGrid 1:=Equiv.ofBijective binaryGrid binaryGrid_bij
theorem binaryOpt_eq (q:Law (Ground 3 1))(hq:IsPI q (fun _=>1/3))
    (H:expect q coverage=threeOpt 1)(i:Fin 4):binaryMass q i=binaryOptMass i:=by
  have E:=binary_stability q hq
  rw [H,sub_self,mul_zero] at E
  have A:|binaryMass q i-binaryOptMass i|≤∑v,|binaryMass q v-binaryOptMass v|:=by
    exact Finset.single_le_sum (fun j _=>abs_nonneg (binaryMass q j-binaryOptMass j)) (Finset.mem_univ i)
  have Z:|binaryMass q i-binaryOptMass i|=0:=by linarith only [A,E,abs_nonneg (binaryMass q i-binaryOptMass i)]
  exact sub_eq_zero.mp (abs_eq_zero.mp Z)
theorem binary_tv (q q':Law (Ground 3 1))(hq:IsPI q (fun _=>1/3))
    (hq':IsPI q' (fun _=>1/3))(H:expect q' coverage=threeOpt 1):
    tvDistance (gridProb q) (gridProb q')=4*(threeOpt 1-expect q coverage):=by
  unfold tvDistance
  rw [←Equiv.sum_comp binaryEquiv]
  change (∑i,|binaryMass q i-binaryMass q' i|)/2=_
  simp_rw [binaryOpt_eq q' hq' H]
  exact binary_stability q hq
theorem binary_nearest:SharpNearest 1 4:=by
  constructor
  · intro q hq
    obtain ⟨q',h',E,_⟩:=one_count_law_attained
    exact ⟨q',h',E,(binary_tv q q' hq h' E).le⟩
  · obtain ⟨q,hq,G,_⟩:=binary_stability_nontrivial
    exact ⟨q,hq,G,fun q' hq' H=>(binary_tv q q' hq hq' H).ge⟩
#print axioms binary_nearest
end
end MathProofs.CorrelationGapBlockGridReduction
