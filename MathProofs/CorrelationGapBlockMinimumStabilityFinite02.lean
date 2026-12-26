import MathProofs.CorrelationGapBlockMinimumUniqueFiniteBound
namespace MathProofs.CorrelationGapBlockGridReduction.FiniteMinTV2
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def roots:Fin 3 → Triple:=FiniteMinimum2.roots
def c : Fin 3 → SortedGrid 2:=FiniteMinimum2.point
def wQ:Fin 3 → ℚ:=![(1/6),(2/3),(1/6)]
theorem c_inj:Function.Injective c:=by unfold c;exact FiniteMinimum2.point_inj
theorem root_eq (i:Fin 3):toTriple (c i)=roots i:=by simp [c,roots,FiniteMinimum2.point,toTriple_tripleToGrid]
theorem w_eq:(fun i=>(wQ i:ℝ))=FiniteMinimum2.weight:=by funext i;fin_cases i <;> norm_num [wQ,FiniteMinimum2.weight] <;> ring
theorem cert00:rationalCert 2 roots ![(-1),(-1),(-1)] (8) ![(-1),(0),(2),(-4)]:=by decide +kernel
theorem mom00:(∑j,(![(-1),(0),(2),(-4)]:Fin 4 → ℚ) j*momentQ 2 j)≤ (∑j,wQ j*(![(-1),(-1),(-1)]:Fin 3 → ℚ) j)-(8)*(0):=by decide +kernel
theorem cert01:rationalCert 2 roots ![(-1),(-1),(1)] (8) ![(-1),(-1/2),(5/2),(-4)]:=by decide +kernel
theorem mom01:(∑j,(![(-1),(-1/2),(5/2),(-4)]:Fin 4 → ℚ) j*momentQ 2 j)≤ (∑j,wQ j*(![(-1),(-1),(1)]:Fin 3 → ℚ) j)-(8)*(0):=by decide +kernel
theorem cert02:rationalCert 2 roots ![(-1),(1),(-1)] (2) ![(-1),(2),(0),(-2)]:=by decide +kernel
theorem mom02:(∑j,(![(-1),(2),(0),(-2)]:Fin 4 → ℚ) j*momentQ 2 j)≤ (∑j,wQ j*(![(-1),(1),(-1)]:Fin 3 → ℚ) j)-(2)*(0):=by decide +kernel
theorem cert03:rationalCert 2 roots ![(-1),(1),(1)] (2) ![(-1),(3/2),(1/2),(-2)]:=by decide +kernel
theorem mom03:(∑j,(![(-1),(3/2),(1/2),(-2)]:Fin 4 → ℚ) j*momentQ 2 j)≤ (∑j,wQ j*(![(-1),(1),(1)]:Fin 3 → ℚ) j)-(2)*(0):=by decide +kernel
theorem cert04:rationalCert 2 roots ![(1),(-1),(-1)] (9) ![(1),(-3/2),(5/2),(-4)]:=by decide +kernel
theorem mom04:(∑j,(![(1),(-3/2),(5/2),(-4)]:Fin 4 → ℚ) j*momentQ 2 j)≤ (∑j,wQ j*(![(1),(-1),(-1)]:Fin 3 → ℚ) j)-(9)*(0):=by decide +kernel
theorem cert05:rationalCert 2 roots ![(1),(-1),(1)] (6) ![(1),(-2),(2),(-2)]:=by decide +kernel
theorem mom05:(∑j,(![(1),(-2),(2),(-2)]:Fin 4 → ℚ) j*momentQ 2 j)≤ (∑j,wQ j*(![(1),(-1),(1)]:Fin 3 → ℚ) j)-(6)*(0):=by decide +kernel
theorem cert06:rationalCert 2 roots ![(1),(1),(-1)] (3) ![(1),(1/2),(1/2),(-2)]:=by decide +kernel
theorem mom06:(∑j,(![(1),(1/2),(1/2),(-2)]:Fin 4 → ℚ) j*momentQ 2 j)≤ (∑j,wQ j*(![(1),(1),(-1)]:Fin 3 → ℚ) j)-(3)*(0):=by decide +kernel
theorem cert07:rationalCert 2 roots ![(1),(1),(1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem mom07:(∑j,(![(1),(0),(0),(0)]:Fin 4 → ℚ) j*momentQ 2 j)≤ (∑j,wQ j*(![(1),(1),(1)]:Fin 3 → ℚ) j)-(0)*(0):=by decide +kernel
theorem certs (s:Fin 3 → Bool):∃k:ℚ,∃a:Fin 4 → ℚ,rationalCert 2 roots (signQ s) k a∧k≤ (9:ℚ)∧
    (∑j,a j*momentQ 2 j)≤ (∑j,wQ j*signQ s j)-k*(0:ℚ):=by
  cases S0:s 0 <;> cases S1:s 1 <;> cases S2:s 2
  · have E:signQ s=![(-1),(-1),(-1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(-1),(-1),(-1)]:Fin 3 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(-1),(-1),(-1)]:Fin 3 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(-1),(-1),(-1)]:Fin 3 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
    rw [E]
    exact ⟨8,![(-1),(0),(2),(-4)],cert00,by norm_num,mom00⟩
  · have E:signQ s=![(-1),(-1),(1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(-1),(-1),(1)]:Fin 3 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(-1),(-1),(1)]:Fin 3 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(-1),(-1),(1)]:Fin 3 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
    rw [E]
    exact ⟨8,![(-1),(-1/2),(5/2),(-4)],cert01,by norm_num,mom01⟩
  · have E:signQ s=![(-1),(1),(-1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(-1),(1),(-1)]:Fin 3 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(-1),(1),(-1)]:Fin 3 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(-1),(1),(-1)]:Fin 3 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
    rw [E]
    exact ⟨2,![(-1),(2),(0),(-2)],cert02,by norm_num,mom02⟩
  · have E:signQ s=![(-1),(1),(1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(-1),(1),(1)]:Fin 3 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(-1),(1),(1)]:Fin 3 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(-1),(1),(1)]:Fin 3 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
    rw [E]
    exact ⟨2,![(-1),(3/2),(1/2),(-2)],cert03,by norm_num,mom03⟩
  · have E:signQ s=![(1),(-1),(-1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(1),(-1),(-1)]:Fin 3 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(1),(-1),(-1)]:Fin 3 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(1),(-1),(-1)]:Fin 3 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
    rw [E]
    exact ⟨9,![(1),(-3/2),(5/2),(-4)],cert04,by norm_num,mom04⟩
  · have E:signQ s=![(1),(-1),(1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(1),(-1),(1)]:Fin 3 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(1),(-1),(1)]:Fin 3 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(1),(-1),(1)]:Fin 3 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
    rw [E]
    exact ⟨6,![(1),(-2),(2),(-2)],cert05,by norm_num,mom05⟩
  · have E:signQ s=![(1),(1),(-1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(1),(1),(-1)]:Fin 3 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(1),(1),(-1)]:Fin 3 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(1),(1),(-1)]:Fin 3 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
    rw [E]
    exact ⟨3,![(1),(1/2),(1/2),(-2)],cert06,by norm_num,mom06⟩
  · have E:signQ s=![(1),(1),(1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(1),(1),(1)]:Fin 3 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(1),(1),(1)]:Fin 3 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(1),(1),(1)]:Fin 3 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
    rw [E]
    exact ⟨0,![(1),(0),(0),(0)],cert07,by norm_num,mom07⟩
theorem minval:sharpMinValue 2=2/3+(0:ℝ)/(2:ℝ)^3:=by norm_num [sharpMinValue]
theorem rigidity (q:Law (Ground 3 2))(hq:IsPI q (fun _=>1/3)):
    expect q coverage=sharpMinValue 2↔gridProb q=massN c (fun i=>(wQ i:ℝ)):=by
  rw [w_eq]
  exact FiniteMinimum2.rigidity q hq
theorem upper (q:Law (Ground 3 2))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (massN c (fun i=>(wQ i:ℝ)))≤ (36:ℝ)*(expect q coverage-sharpMinValue 2):=by
  have E:=unique_finite_tv_upper (by decide:0 < 2) c c_inj roots root_eq wQ (0:ℚ) (9:ℚ) (by norm_num [minval]) certs q hq
  norm_num at E
  exact E
def witnessRoots:Fin 4 → Triple:=![(0,0,0),(0,1,1),(0,1,2),(1,1,1)]
def witnessPoint (i:Fin 4):SortedGrid 2:=tripleToGrid (witnessRoots i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
def witnessQ:Fin 4 → ℚ:=![(2/9),(1/3),(1/3),(1/9)]
def witnessWeight (i:Fin 4):ℝ:=(witnessQ i:ℝ)
def witnessSign:Fin 3 → Bool:=![(true),(false),(false)]
theorem witness_moments:GridMoments (massN witnessPoint witnessWeight):=by
  intro j
  rw [massN_weighted_sum]
  fin_cases j <;> norm_num [witnessPoint,witnessRoots,witnessWeight,witnessQ,gridFeature,momentVector,
    toTriple_tripleToGrid,tripleS,tripleD,tripleC,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem witness_prod:(∑x,massN witnessPoint witnessWeight x*gridProd x)=(1/9:ℝ):=by
  rw [massN_weighted_sum]
  norm_num [witnessPoint,witnessRoots,witnessWeight,witnessQ,gridProd,toTriple_tripleToGrid,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem witness_reward (j:Fin 4):signReward c witnessSign (witnessPoint j)=(rewardQ roots (signQ witnessSign) (witnessRoots j):ℝ):=by
  rw [←show toTriple (witnessPoint j)=witnessRoots j by simp [witnessPoint,toTriple_tripleToGrid],rewardQ_cast c c_inj roots root_eq]
  simp_rw [signQ_cast,rewardR_sign]
theorem witness_score:(∑x,massN witnessPoint witnessWeight x*signReward c witnessSign x)=(1/3:ℝ):=by
  rw [massN_weighted_sum]
  simp_rw [witness_reward,witnessWeight]
  have E:(∑i,witnessQ i*rewardQ roots (signQ witnessSign) (witnessRoots i))=(1/3:ℚ):=by decide +kernel
  have F:((∑i,witnessQ i*rewardQ roots (signQ witnessSign) (witnessRoots i):ℚ):ℝ)=(1/3:ℝ):=by rw [E];norm_num
  push_cast at F
  exact F
theorem baseline_score:(∑j,(wQ j:ℝ)*signReal (witnessSign j))=(-2/3:ℝ):=by
  have E:(∑j,wQ j*signQ witnessSign j)=(-2/3:ℚ):=by decide +kernel
  have F:((∑j,wQ j*signQ witnessSign j:ℚ):ℝ)=(-2/3:ℝ):=by rw [E];norm_num
  push_cast at F
  simpa only [signQ_cast] using F

theorem sharp:
    ∃q:Law (Ground 3 2),IsPI q (fun _=>1/3)∧expect q coverage-sharpMinValue 2=(1/72:ℝ)∧
      tvDistance (gridProb q) (massN c (fun i=>(wQ i:ℝ)))=(36:ℝ)*(expect q coverage-sharpMinValue 2):=by
  have N:∀i,0≤ witnessWeight i:=by intro i;fin_cases i <;> norm_num [witnessWeight,witnessQ]
  obtain ⟨q,hq,E⟩:=gridMoments_realize (by decide:1 < 2) (massN witnessPoint witnessWeight)
    (massN_nonneg witnessPoint witnessWeight N) witness_moments
  have P:=gridProd_gap (by decide:0 < 2) q hq
  rw [E,witness_prod] at P
  have G:expect q coverage-sharpMinValue 2=(1/72:ℝ):=by rw [minval];norm_num at P ⊢;linarith
  have U:=upper q hq
  have D:=(signReward_tv c c_inj (gridProb q) (gridProb_nonneg q hq) (fun i=>(wQ i:ℝ))).1 witnessSign
  rw [E,witness_score,baseline_score] at D
  rw [E,G] at U
  refine ⟨q,hq,G,?_⟩
  rw [E,G]
  linarith only [D,U]
#print axioms upper
#print axioms rigidity
#print axioms sharp
end
end MathProofs.CorrelationGapBlockGridReduction.FiniteMinTV2
