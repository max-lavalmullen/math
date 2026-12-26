import MathProofs.CorrelationGapBlockMinimumThreeTightStability
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0

def sixRoots:Fin 6→Triple:=![(0,0,0),(0,1,1),(0,2,2),(0,3,3),(1,1,1),(0,1,2)]
def sixPoint (i:Fin 6):SortedGrid 3:=tripleToGrid (sixRoots i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
theorem six_inj:Function.Injective sixPoint:=by
  intro i j E
  have H:=congrArg toTriple E
  fin_cases i <;> fin_cases j <;> norm_num [sixPoint,sixRoots,toTriple_tripleToGrid] at H ⊢

theorem sharpType_iff (x:SortedGrid 3):sharpType (toTriple x)=true↔∃i,x=sixPoint i:=by
  constructor
  · intro H
    unfold sharpType at H
    simp only [Bool.or_eq_true,beq_iff_eq] at H
    rcases H with (((((H|H)|H)|H)|H)|H)
    all_goals first
      | exact ⟨0,toTriple_injective 3 (by simpa [sixPoint,sixRoots,toTriple_tripleToGrid] using H)⟩
      | exact ⟨1,toTriple_injective 3 (by simpa [sixPoint,sixRoots,toTriple_tripleToGrid] using H)⟩
      | exact ⟨2,toTriple_injective 3 (by simpa [sixPoint,sixRoots,toTriple_tripleToGrid,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] using H)⟩
      | exact ⟨3,toTriple_injective 3 (by simpa [sixPoint,sixRoots,toTriple_tripleToGrid,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] using H)⟩
      | exact ⟨4,toTriple_injective 3 (by simpa [sixPoint,sixRoots,toTriple_tripleToGrid,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] using H)⟩
      | exact ⟨5,toTriple_injective 3 (by simpa [sixPoint,sixRoots,toTriple_tripleToGrid,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] using H)⟩
  · rintro ⟨i,rfl⟩
    fin_cases i <;> decide +kernel

theorem zero_slack_support (p:SortedGrid 3→ℝ)(pn:∀x,0≤ p x)(H:outsideSlack p=0):
    ∀x,(∀i,x≠sixPoint i)→p x=0:=by
  intro x out
  have E:sharpType (toTriple x)=false:=by
    cases K:sharpType (toTriple x)
    · rfl
    · obtain ⟨i,I⟩:=(sharpType_iff x).mp K
      exact False.elim (out i I)
  have V:(p x*(slackQ (toTriple x):ℝ))≤outsideSlack p:=by
    apply single_le_sum _ (mem_univ x)
    intro y _
    apply mul_nonneg (pn y)
    unfold slackQ
    split_ifs <;> norm_num
  rw [H] at V
  norm_num [slackQ,E] at V
  linarith [pn x]

def triangleWeight (a b c:ℝ):Fin 6→ℝ:=
  ![a/6+c/9,b/2,a/2,b/6+c/9,(a+b)/3+4*c/9,c/3]

theorem supported_triangle (p:SortedGrid 3→ℝ)(pn:∀x,0≤ p x)(mom:GridMoments p)
    (supp:∀x,(∀i,x≠sixPoint i)→p x=0):
    ∃a b c:ℝ,0≤ a∧0≤ b∧0≤ c∧a+b+c=1∧p=massN sixPoint (triangleWeight a b c):=by
  let a:=2*p (sixPoint 2)
  let b:=2*p (sixPoint 1)
  let c:=3*p (sixPoint 5)
  have a0:0≤ a:=by exact mul_nonneg (by norm_num) (pn (sixPoint 2))
  have b0:0≤ b:=by exact mul_nonneg (by norm_num) (pn (sixPoint 1))
  have c0:0≤ c:=by exact mul_nonneg (by norm_num) (pn (sixPoint 5))
  have F (i:Fin 6)(j:Fin 4):gridFeature (sixPoint i) j=
      (![![1,0,0,0],![1,2,2,1],![1,4,8,4],![1,6,18,9],![1,3,3,3],![1,3,5,2]]:Fin 6→Fin 4→ℝ) i j:=by
    fin_cases i <;> fin_cases j <;> norm_num [sixPoint,sixRoots,gridFeature,toTriple_tripleToGrid,tripleS,tripleD,tripleC,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail]
  have M:=supported_moments p sixPoint six_inj supp mom
  simp_rw [F] at M
  have A:=M 0
  have B:=M 1
  have C:=M 2
  have D:=M 3
  norm_num [momentVector,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail] at A B C D
  change p (sixPoint 0)+(p (sixPoint 1)+(p (sixPoint 2)+(p (sixPoint 3)+(p (sixPoint 4)+p (sixPoint 5)))))=1 at A
  change p (sixPoint 1)*2+(p (sixPoint 2)*4+(p (sixPoint 3)*6+(p (sixPoint 4)*3+p (sixPoint 5)*3)))=3 at B
  change p (sixPoint 0)*0+(p (sixPoint 1)*2+(p (sixPoint 2)*8+(p (sixPoint 3)*18+(p (sixPoint 4)*3+p (sixPoint 5)*5))))=5 at C
  change p (sixPoint 0)*0+(p (sixPoint 1)*1+(p (sixPoint 2)*4+(p (sixPoint 3)*9+(p (sixPoint 4)*3+p (sixPoint 5)*2))))=3 at D
  refine ⟨a,b,c,a0,b0,c0,?_,?_⟩
  · dsimp [a,b,c]
    linarith only [A,B,C,D]
  · apply massN_eq_of_support p sixPoint six_inj _ supp
    intro i
    fin_cases i
    · change p (sixPoint 0)=a/6+c/9
      dsimp [a,b,c]; linarith only [A,B,C,D]
    · change p (sixPoint 1)=b/2
      dsimp [b]; ring
    · change p (sixPoint 2)=a/2
      dsimp [a]; ring
    · change p (sixPoint 3)=b/6+c/9
      dsimp [a,b,c]; linarith only [A,B,C,D]
    · change p (sixPoint 4)=(a+b)/3+4*c/9
      dsimp [a,b,c]; linarith only [A,B,C,D]
    · change p (sixPoint 5)=c/3
      dsimp [c]; ring

theorem triangle_moments (a b c:ℝ)(S:a+b+c=1):GridMoments (massN sixPoint (triangleWeight a b c)):=by
  intro j
  rw [massN_weighted_sum]
  fin_cases j <;> norm_num [triangleWeight,sixPoint,sixRoots,gridFeature,momentVector,toTriple_tripleToGrid,tripleS,tripleD,tripleC,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> linarith
theorem triangle_prod (a b c:ℝ)(S:a+b+c=1):
    ∑x,massN sixPoint (triangleWeight a b c) x*gridProd x=1/3+c/9:=by
  rw [massN_weighted_sum]
  norm_num [triangleWeight,sixPoint,sixRoots,gridProd,toTriple_tripleToGrid,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  linarith
theorem triangle_sign (i:Fin 6):signReward pt witnessSign (sixPoint i)=(![1,-1,-1,1,1,1]:Fin 6→ℝ) i:=by
  fin_cases i
  · change signReward pt witnessSign (sixPoint 0)=1
    rw [show sixPoint 0=pt 0 by rfl,signReward_eval pt FiniteMinimum3.point_inj]
    norm_num [witnessSign,signReal] <;> decide
  · change signReward pt witnessSign (sixPoint 1)= -1
    rw [show sixPoint 1=pt 1 by rfl,signReward_eval pt FiniteMinimum3.point_inj]
    norm_num [witnessSign,signReal] <;> decide
  · change signReward pt witnessSign (sixPoint 2)= -1
    rw [show sixPoint 2=pt 2 by rfl,signReward_eval pt FiniteMinimum3.point_inj]
    norm_num [witnessSign,signReal] <;> decide
  · change signReward pt witnessSign (sixPoint 3)=1
    rw [show sixPoint 3=pt 3 by rfl,signReward_eval pt FiniteMinimum3.point_inj]
    norm_num [witnessSign,signReal] <;> decide
  · change signReward pt witnessSign (sixPoint 4)=1
    rw [show sixPoint 4=pt 4 by rfl,signReward_eval pt FiniteMinimum3.point_inj]
    norm_num [witnessSign,signReal] <;> decide
  · change signReward pt witnessSign (sixPoint 5)=1
    apply signReward_out
    intro i E
    have H:=congrArg toTriple E
    fin_cases i <;> revert H <;> decide +kernel

theorem triangle_lower (q r:Law (Ground 3 3))(hq:IsPI q (fun _=>1/3))(hr:IsPI r (fun _=>1/3))
    (R:expect r coverage=sharpMinValue 3)(a b c:ℝ)(S:a+b+c=1)(E:gridProb q=massN sixPoint (triangleWeight a b c)):
    (243/2)*(expect q coverage-sharpMinValue 3)≤tvDistance (gridProb q) (gridProb r):=by
  obtain ⟨t,t0,t1,T⟩:=(FiniteMinimum3.rigidity r hr).mp R
  have H:=(signReward_tv pt FiniteMinimum3.point_inj (gridProb q) (gridProb_nonneg q hq) (weight t)).1 witnessSign
  rw [E,massN_weighted_sum] at H
  simp_rw [triangle_sign] at H
  have E1:∑i,triangleWeight a b c i*(![1,-1,-1,1,1,1]:Fin 6→ℝ) i=c:=by
    norm_num [triangleWeight,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> ring
  have E2:∑i,weight t i*signReal (witnessSign i)=0:=by
    norm_num [weight,FiniteMinimum3.weight,witnessSign,signReal,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> ring
  rw [E1,E2,← E,← T] at H
  have G:=gridProd_gap (by decide:0 < 3) q hq
  rw [E,triangle_prod a b c S] at G
  norm_num [sharpMinValue] at G ⊢
  linarith only [G,H]

theorem sharp_triangle_iff (q:Law (Ground 3 3))(hq:IsPI q (fun _=>1/3)):
    (∀r:Law (Ground 3 3),IsPI r (fun _=>1/3)→expect r coverage=sharpMinValue 3→
      (243/2)*(expect q coverage-sharpMinValue 3)≤tvDistance (gridProb q) (gridProb r))↔
      ∃a b c:ℝ,0≤ a∧0≤ b∧0≤ c∧a+b+c=1∧gridProb q=massN sixPoint (triangleWeight a b c):=by
  constructor
  · intro H
    obtain ⟨r,hr,R,U⟩:=tight_actual_upper q hq
    have V:=H r hr R
    have T:=outsideSlack_nonneg (gridProb q) (gridProb_nonneg q hq)
    have Z:outsideSlack (gridProb q)=0:=by linarith only [U,V,T]
    exact supported_triangle _ (gridProb_nonneg q hq) (gridProb_has_moments (by decide) q hq) (zero_slack_support _ (gridProb_nonneg q hq) Z)
  · rintro ⟨a,b,c,a0,b0,c0,S,E⟩ r hr R
    exact triangle_lower q r hq hr R a b c S E

theorem sharp_triangle_realized (a b c:ℝ)(a0:0≤ a)(b0:0≤ b)(c0:0≤ c)(S:a+b+c=1):
    ∃q:Law (Ground 3 3),IsPI q (fun _=>1/3)∧gridProb q=massN sixPoint (triangleWeight a b c):=by
  have N:∀i,0≤triangleWeight a b c i:=by
    intro i
    fin_cases i <;> norm_num [triangleWeight,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> positivity
  exact gridMoments_realize (by decide:1 < 3) _ (massN_nonneg sixPoint _ N) (triangle_moments a b c S)

#print axioms sharp_triangle_iff
#print axioms sharp_triangle_realized
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV
