import MathProofs.CorrelationGapBlockMinimumThreeGlobalGroups
import MathProofs.CorrelationGapBlockEndpointFaceExposure
import MathProofs.CorrelationGapBlockAffineDiameter
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
open MathProofs.FiniteMomentCompression
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 100000
def fullTypes:Fin 20→Triple:=![(0, 0, 0),(0, 0, 1),(0, 0, 2),(0, 0, 3),(0, 1, 1),(0, 1, 2),(0, 1, 3),(0, 2, 2),(0, 2, 3),(0, 3, 3),(1, 1, 1),(1, 1, 2),(1, 1, 3),(1, 2, 2),(1, 2, 3),(1, 3, 3),(2, 2, 2),(2, 2, 3),(2, 3, 3),(3, 3, 3)]
def fullGrid (i:Fin 20):SortedGrid 3:=tripleToGrid (fullTypes i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
theorem fullGrid_surj (x:SortedGrid 3):∃i:Fin 20,x=fullGrid i:=by
  have B:=toTriple_le x
  have S:=toTriple_sorted x
  generalize E:toTriple x=t at B S
  rcases t with ⟨i,j,k⟩
  rcases B with ⟨hi,hj,hk⟩
  rcases S with ⟨hij,hjk⟩
  interval_cases i <;> interval_cases j <;> interval_cases k <;> norm_num at hij hjk
  all_goals first
    | exact ⟨0,toTriple_injective 3 (by rw [E];rfl)⟩
    | exact ⟨1,toTriple_injective 3 (by rw [E];rfl)⟩
    | exact ⟨2,toTriple_injective 3 (by rw [E];rfl)⟩
    | exact ⟨3,toTriple_injective 3 (by rw [E];rfl)⟩
    | exact ⟨4,toTriple_injective 3 (by rw [E];rfl)⟩
    | exact ⟨5,toTriple_injective 3 (by rw [E];rfl)⟩
    | exact ⟨6,toTriple_injective 3 (by rw [E];rfl)⟩
    | exact ⟨7,toTriple_injective 3 (by rw [E];rfl)⟩
    | exact ⟨8,toTriple_injective 3 (by rw [E];rfl)⟩
    | exact ⟨9,toTriple_injective 3 (by rw [E];rfl)⟩
    | exact ⟨10,toTriple_injective 3 (by rw [E];rfl)⟩
    | exact ⟨11,toTriple_injective 3 (by rw [E];rfl)⟩
    | exact ⟨12,toTriple_injective 3 (by rw [E];rfl)⟩
    | exact ⟨13,toTriple_injective 3 (by rw [E];rfl)⟩
    | exact ⟨14,toTriple_injective 3 (by rw [E];rfl)⟩
    | exact ⟨15,toTriple_injective 3 (by rw [E];rfl)⟩
    | exact ⟨16,toTriple_injective 3 (by rw [E];rfl)⟩
    | exact ⟨17,toTriple_injective 3 (by rw [E];rfl)⟩
    | exact ⟨18,toTriple_injective 3 (by rw [E];rfl)⟩
    | exact ⟨19,toTriple_injective 3 (by rw [E];rfl)⟩
def fullFeatures:Fin 20→Fin 4→ℤ:=![![1,0,0,0],![1,1,1,0],![1,2,4,0],![1,3,9,0],![1,2,2,1],![1,3,5,2],![1,4,10,3],![1,4,8,4],![1,5,13,6],![1,6,18,9],![1,3,3,3],![1,4,6,5],![1,5,11,7],![1,5,9,8],![1,6,14,11],![1,7,19,15],![1,6,12,12],![1,7,17,16],![1,8,22,21],![1,9,27,27]]
theorem full_feature_eval (i:Fin 20)(j:Fin 4):gridFeature (fullGrid i) j=(fullFeatures i j:ℝ):=by
  fin_cases i <;> fin_cases j <;> norm_num [fullGrid,fullTypes,fullFeatures,gridFeature,toTriple_tripleToGrid,tripleS,tripleD,tripleC,
    Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

theorem fullGrid_inj:Function.Injective fullGrid:=by
  intro i j E
  have H:=congrArg toTriple E
  simp only [fullGrid,toTriple_tripleToGrid] at H
  exact (show Function.Injective fullTypes by decide +kernel) H

def equiv:Fin 20 ≃ SortedGrid 3:=Equiv.ofBijective fullGrid
  ⟨fullGrid_inj,fun x=>by obtain ⟨i,E⟩:=fullGrid_surj x;exact ⟨i,E.symm⟩⟩

theorem reindex (f:SortedGrid 3→ℝ):(∑i:Fin 20,f (fullGrid i))=∑x,f x:=equiv.sum_comp f

def feature:Fin 20→Fin 5→ℚ:=![![1,0,0,0,0],![1,1,1,0,0],![1,2,4,0,0],![1,3,9,0,0],![1,2,2,1,0],![1,3,5,2,0],![1,4,10,3,0],![1,4,8,4,0],![1,5,13,6,0],![1,6,18,9,0],![1,3,3,3,1],![1,4,6,5,2],![1,5,11,7,3],![1,5,9,8,4],![1,6,14,11,6],![1,7,19,15,9],![1,6,12,12,8],![1,7,17,16,12],![1,8,22,21,18],![1,9,27,27,27]]
def feat (i:Fin 20)(j:Fin 5):ℝ:=(feature i j:ℝ)
def target (g:ℝ):Fin 5→ℝ:=![1,3,5,3,1/3+g]

theorem feature_moment (i:Fin 20)(j:Fin 4):feat i j.castSucc=gridFeature (fullGrid i) j:=by
  rw [full_feature_eval]
  fin_cases i <;> fin_cases j <;> norm_num [feat,feature,fullFeatures,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail]

theorem feature_prod (i:Fin 20):feat i 4=gridProd (fullGrid i):=by
  fin_cases i <;> norm_num [feat,feature,gridProd,fullGrid,fullTypes,toTriple_tripleToGrid,Matrix.cons_val_succ,Matrix.cons_val_four,Matrix.cons_val_three,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

theorem constant:∀i,feat i 0=1:=by intro i;fin_cases i <;> norm_num [feat,feature]

def weights (p:SortedGrid 3→ℝ):Fin 20→ℝ:=fun i=>p (fullGrid i)

theorem moments (p:SortedGrid 3→ℝ)(g:ℝ)(M:GridMoments p)(P:(∑x,p x*gridProd x)=1/3+g):
    ∀j,∑i,weights p i*feat i j=target g j:=by
  intro j
  fin_cases j
  · have H:=M 0
    rw [←reindex (fun x=>p x*gridFeature x 0)] at H
    norm_num [weights,←feature_moment,target,momentVector] at H ⊢ <;> exact H
  · have H:=M 1
    rw [←reindex (fun x=>p x*gridFeature x 1)] at H
    norm_num [weights,←feature_moment,target,momentVector] at H ⊢ <;> exact H
  · have H:=M 2
    rw [←reindex (fun x=>p x*gridFeature x 2)] at H
    norm_num [weights,←feature_moment,target,momentVector] at H ⊢ <;> exact H
  · have H:=M 3
    rw [←reindex (fun x=>p x*gridFeature x 3)] at H
    norm_num [weights,←feature_moment,target,momentVector] at H ⊢ <;> exact H
  · change (∑i,weights p i*feat i 4)=target g 4
    simp_rw [weights,feature_prod]
    rw [reindex (fun x=>p x*gridProd x)]
    simpa [target,Matrix.cons_val_four] using P

theorem tv (p q:SortedGrid 3→ℝ):tvDistance p q=MathProofs.DiametralMixtures.tv (weights p) (weights q):=by
  unfold tvDistance MathProofs.DiametralMixtures.tv weights
  rw [reindex (fun x=>|p x-q x|)]

theorem support_iff (p:SortedGrid 3→ℝ)(S:Finset (Fin 20)):
    supportedOn p (S.image fullTypes) ↔ posSupport (weights p) ⊆ S:=by
  constructor
  · intro H i hi
    have A:=H (fullGrid i) ((mem_posSupport (weights p) i).mp hi)
    simp only [fullGrid,toTriple_tripleToGrid] at A
    obtain ⟨j,hj,E⟩:=Finset.mem_image.mp A
    have I:Function.Injective fullTypes:=by decide +kernel
    rwa [I E] at hj
  · intro H x px
    obtain ⟨i,rfl⟩:=fullGrid_surj x
    have iS:=H ((mem_posSupport (weights p) i).mpr px)
    simp only [fullGrid,toTriple_tripleToGrid]
    exact Finset.mem_image.mpr ⟨i,iS,rfl⟩

/-- The inverse reindexing realizes every nonnegative moment vector
as an actual pairwise-independent bit law. -/
def fromWeights (p:Fin 20→ℝ):SortedGrid 3→ℝ:=fun x=>p (equiv.symm x)

theorem weight_roundtrip (p:Fin 20→ℝ):weights (fromWeights p)=p:=by
  funext i
  change p (equiv.symm (equiv i))=p i
  simp

theorem from_moments (p:Fin 20→ℝ)(g:ℝ)(M:∀j,∑i,p i*feat i j=target g j):
    GridMoments (fromWeights p)∧(∑x,fromWeights p x*gridProd x)=1/3+g:=by
  constructor
  · intro j
    rw [←reindex (fun x=>fromWeights p x*gridFeature x j)]
    simp_rw [←feature_moment]
    have H:=M j.castSucc
    have E (i:Fin 20):fromWeights p (fullGrid i)=p i:=congrFun (weight_roundtrip p) i
    simp_rw [E]
    fin_cases j <;> norm_num [target,momentVector] at H ⊢ <;> exact H
  · rw [←reindex (fun x=>fromWeights p x*gridProd x)]
    simp_rw [←feature_prod]
    have E (i:Fin 20):fromWeights p (fullGrid i)=p i:=congrFun (weight_roundtrip p) i
    simp_rw [E]
    simpa [target] using M 4

theorem realize (p:Fin 20→ℝ)(g:ℝ)(pn:∀i,0≤p i)(M:∀j,∑i,p i*feat i j=target g j):
    ∃q:Law (Ground 3 3),IsPI q (fun _=>1/3)∧gridProb q=fromWeights p∧
      (∑x,gridProb q x*gridProd x)=1/3+g:=by
  obtain ⟨mom,P⟩:=from_moments p g M
  obtain ⟨q,qpi,E⟩:=gridMoments_realize (by decide) (fromWeights p) (fun x=>pn _) mom
  exact ⟨q,qpi,E,by rwa [E]⟩

#print axioms weight_roundtrip
#print axioms from_moments
#print axioms realize
#print axioms fullGrid_inj
#print axioms moments
#print axioms tv
#print axioms support_iff
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid
