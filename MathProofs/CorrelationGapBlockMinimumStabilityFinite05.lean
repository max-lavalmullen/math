import MathProofs.CorrelationGapBlockMinimumUniqueFiniteBound
namespace MathProofs.CorrelationGapBlockGridReduction.FiniteMinTV5
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def roots:Fin 4 → Triple:=FiniteMinimum5.roots
def c : Fin 4 → SortedGrid 5:=FiniteMinimum5.point
def wQ:Fin 4 → ℚ:=![(1/15),(1/15),(4/15),(3/5)]
theorem c_inj:Function.Injective c:=by unfold c;exact FiniteMinimum5.point_inj
theorem root_eq (i:Fin 4):toTriple (c i)=roots i:=by simp [c,roots,FiniteMinimum5.point,toTriple_tripleToGrid]
theorem w_eq:(fun i=>(wQ i:ℝ))=FiniteMinimum5.weight:=by funext i;fin_cases i <;> norm_num [wQ,FiniteMinimum5.weight] <;> ring
theorem cert00:rationalCert 5 roots ![(-1),(-1),(-1),(-1)] (20) ![(39),(-9),(13),(-24)]:=by decide +kernel
theorem mom00:(∑j,(![(39),(-9),(13),(-24)]:Fin 4 → ℚ) j*momentQ 5 j)≤ (∑j,wQ j*(![(-1),(-1),(-1),(-1)]:Fin 4 → ℚ) j)-(20)*(8/3):=by decide +kernel
theorem cert01:rationalCert 5 roots ![(-1),(-1),(-1),(1)] (66/5) ![(23),(-27/5),(41/5),(-76/5)]:=by decide +kernel
theorem mom01:(∑j,(![(23),(-27/5),(41/5),(-76/5)]:Fin 4 → ℚ) j*momentQ 5 j)≤ (∑j,wQ j*(![(-1),(-1),(-1),(1)]:Fin 4 → ℚ) j)-(66/5)*(8/3):=by decide +kernel
theorem cert02:rationalCert 5 roots ![(-1),(-1),(1),(-1)] (46/5) ![(23),(-27/5),(31/5),(-56/5)]:=by decide +kernel
theorem mom02:(∑j,(![(23),(-27/5),(31/5),(-56/5)]:Fin 4 → ℚ) j*momentQ 5 j)≤ (∑j,wQ j*(![(-1),(-1),(1),(-1)]:Fin 4 → ℚ) j)-(46/5)*(8/3):=by decide +kernel
theorem cert03:rationalCert 5 roots ![(-1),(-1),(1),(1)] (42/5) ![(19),(-9/2),(53/10),(-48/5)]:=by decide +kernel
theorem mom03:(∑j,(![(19),(-9/2),(53/10),(-48/5)]:Fin 4 → ℚ) j*momentQ 5 j)≤ (∑j,wQ j*(![(-1),(-1),(1),(1)]:Fin 4 → ℚ) j)-(42/5)*(8/3):=by decide +kernel
theorem cert04:rationalCert 5 roots ![(-1),(1),(-1),(-1)] (114/5) ![(47),(-58/5),(74/5),(-134/5)]:=by decide +kernel
theorem mom04:(∑j,(![(47),(-58/5),(74/5),(-134/5)]:Fin 4 → ℚ) j*momentQ 5 j)≤ (∑j,wQ j*(![(-1),(1),(-1),(-1)]:Fin 4 → ℚ) j)-(114/5)*(8/3):=by decide +kernel
theorem cert05:rationalCert 5 roots ![(-1),(1),(-1),(1)] (16) ![(31),(-8),(10),(-18)]:=by decide +kernel
theorem mom05:(∑j,(![(31),(-8),(10),(-18)]:Fin 4 → ℚ) j*momentQ 5 j)≤ (∑j,wQ j*(![(-1),(1),(-1),(1)]:Fin 4 → ℚ) j)-(16)*(8/3):=by decide +kernel
theorem cert06:rationalCert 5 roots ![(-1),(1),(1),(-1)] (12) ![(31),(-8),(8),(-14)]:=by decide +kernel
theorem mom06:(∑j,(![(31),(-8),(8),(-14)]:Fin 4 → ℚ) j*momentQ 5 j)≤ (∑j,wQ j*(![(-1),(1),(1),(-1)]:Fin 4 → ℚ) j)-(12)*(8/3):=by decide +kernel
theorem cert07:rationalCert 5 roots ![(-1),(1),(1),(1)] (66/5) ![(31),(-8),(42/5),(-74/5)]:=by decide +kernel
theorem mom07:(∑j,(![(31),(-8),(42/5),(-74/5)]:Fin 4 → ℚ) j*momentQ 5 j)≤ (∑j,wQ j*(![(-1),(1),(1),(1)]:Fin 4 → ℚ) j)-(66/5)*(8/3):=by decide +kernel
theorem cert08:rationalCert 5 roots ![(1),(-1),(-1),(-1)] (74/5) ![(25),(-23/5),(49/5),(-94/5)]:=by decide +kernel
theorem mom08:(∑j,(![(25),(-23/5),(49/5),(-94/5)]:Fin 4 → ℚ) j*momentQ 5 j)≤ (∑j,wQ j*(![(1),(-1),(-1),(-1)]:Fin 4 → ℚ) j)-(74/5)*(8/3):=by decide +kernel
theorem cert09:rationalCert 5 roots ![(1),(-1),(-1),(1)] (8) ![(9),(-1),(5),(-10)]:=by decide +kernel
theorem mom09:(∑j,(![(9),(-1),(5),(-10)]:Fin 4 → ℚ) j*momentQ 5 j)≤ (∑j,wQ j*(![(1),(-1),(-1),(1)]:Fin 4 → ℚ) j)-(8)*(8/3):=by decide +kernel
theorem cert10:rationalCert 5 roots ![(1),(-1),(1),(-1)] (48/7) ![(103/7),(-16/7),(34/7),(-66/7)]:=by decide +kernel
theorem mom10:(∑j,(![(103/7),(-16/7),(34/7),(-66/7)]:Fin 4 → ℚ) j*momentQ 5 j)≤ (∑j,wQ j*(![(1),(-1),(1),(-1)]:Fin 4 → ℚ) j)-(48/7)*(8/3):=by decide +kernel
theorem cert11:rationalCert 5 roots ![(1),(-1),(1),(1)] (6/5) ![(1),(4/5),(4/5),(-2)]:=by decide +kernel
theorem mom11:(∑j,(![(1),(4/5),(4/5),(-2)]:Fin 4 → ℚ) j*momentQ 5 j)≤ (∑j,wQ j*(![(1),(-1),(1),(1)]:Fin 4 → ℚ) j)-(6/5)*(8/3):=by decide +kernel
theorem cert12:rationalCert 5 roots ![(1),(1),(-1),(-1)] (88/5) ![(33),(-36/5),(58/5),(-108/5)]:=by decide +kernel
theorem mom12:(∑j,(![(33),(-36/5),(58/5),(-108/5)]:Fin 4 → ℚ) j*momentQ 5 j)≤ (∑j,wQ j*(![(1),(1),(-1),(-1)]:Fin 4 → ℚ) j)-(88/5)*(8/3):=by decide +kernel
theorem cert13:rationalCert 5 roots ![(1),(1),(-1),(1)] (54/5) ![(17),(-18/5),(34/5),(-64/5)]:=by decide +kernel
theorem mom13:(∑j,(![(17),(-18/5),(34/5),(-64/5)]:Fin 4 → ℚ) j*momentQ 5 j)≤ (∑j,wQ j*(![(1),(1),(-1),(1)]:Fin 4 → ℚ) j)-(54/5)*(8/3):=by decide +kernel
theorem cert14:rationalCert 5 roots ![(1),(1),(1),(-1)] (34/5) ![(17),(-18/5),(24/5),(-44/5)]:=by decide +kernel
theorem mom14:(∑j,(![(17),(-18/5),(24/5),(-44/5)]:Fin 4 → ℚ) j*momentQ 5 j)≤ (∑j,wQ j*(![(1),(1),(1),(-1)]:Fin 4 → ℚ) j)-(34/5)*(8/3):=by decide +kernel
theorem cert15:rationalCert 5 roots ![(1),(1),(1),(1)] (0) ![(1),(0),(0),(0)]:=by decide +kernel
theorem mom15:(∑j,(![(1),(0),(0),(0)]:Fin 4 → ℚ) j*momentQ 5 j)≤ (∑j,wQ j*(![(1),(1),(1),(1)]:Fin 4 → ℚ) j)-(0)*(8/3):=by decide +kernel
theorem certs (s:Fin 4 → Bool):∃k:ℚ,∃a:Fin 4 → ℚ,rationalCert 5 roots (signQ s) k a∧k≤ (114/5:ℚ)∧
    (∑j,a j*momentQ 5 j)≤ (∑j,wQ j*signQ s j)-k*(8/3:ℚ):=by
  cases S0:s 0 <;> cases S1:s 1 <;> cases S2:s 2 <;> cases S3:s 3
  · have E:signQ s=![(-1),(-1),(-1),(-1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(-1),(-1),(-1),(-1)]:Fin 4 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(-1),(-1),(-1),(-1)]:Fin 4 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(-1),(-1),(-1),(-1)]:Fin 4 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
      · change signQ s 3=(![(-1),(-1),(-1),(-1)]:Fin 4 → ℚ) 3
        simp [signQ,S3] <;> decide +kernel
    rw [E]
    exact ⟨20,![(39),(-9),(13),(-24)],cert00,by norm_num,mom00⟩
  · have E:signQ s=![(-1),(-1),(-1),(1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(-1),(-1),(-1),(1)]:Fin 4 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(-1),(-1),(-1),(1)]:Fin 4 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(-1),(-1),(-1),(1)]:Fin 4 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
      · change signQ s 3=(![(-1),(-1),(-1),(1)]:Fin 4 → ℚ) 3
        simp [signQ,S3] <;> decide +kernel
    rw [E]
    exact ⟨66/5,![(23),(-27/5),(41/5),(-76/5)],cert01,by norm_num,mom01⟩
  · have E:signQ s=![(-1),(-1),(1),(-1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(-1),(-1),(1),(-1)]:Fin 4 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(-1),(-1),(1),(-1)]:Fin 4 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(-1),(-1),(1),(-1)]:Fin 4 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
      · change signQ s 3=(![(-1),(-1),(1),(-1)]:Fin 4 → ℚ) 3
        simp [signQ,S3] <;> decide +kernel
    rw [E]
    exact ⟨46/5,![(23),(-27/5),(31/5),(-56/5)],cert02,by norm_num,mom02⟩
  · have E:signQ s=![(-1),(-1),(1),(1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(-1),(-1),(1),(1)]:Fin 4 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(-1),(-1),(1),(1)]:Fin 4 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(-1),(-1),(1),(1)]:Fin 4 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
      · change signQ s 3=(![(-1),(-1),(1),(1)]:Fin 4 → ℚ) 3
        simp [signQ,S3] <;> decide +kernel
    rw [E]
    exact ⟨42/5,![(19),(-9/2),(53/10),(-48/5)],cert03,by norm_num,mom03⟩
  · have E:signQ s=![(-1),(1),(-1),(-1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(-1),(1),(-1),(-1)]:Fin 4 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(-1),(1),(-1),(-1)]:Fin 4 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(-1),(1),(-1),(-1)]:Fin 4 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
      · change signQ s 3=(![(-1),(1),(-1),(-1)]:Fin 4 → ℚ) 3
        simp [signQ,S3] <;> decide +kernel
    rw [E]
    exact ⟨114/5,![(47),(-58/5),(74/5),(-134/5)],cert04,by norm_num,mom04⟩
  · have E:signQ s=![(-1),(1),(-1),(1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(-1),(1),(-1),(1)]:Fin 4 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(-1),(1),(-1),(1)]:Fin 4 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(-1),(1),(-1),(1)]:Fin 4 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
      · change signQ s 3=(![(-1),(1),(-1),(1)]:Fin 4 → ℚ) 3
        simp [signQ,S3] <;> decide +kernel
    rw [E]
    exact ⟨16,![(31),(-8),(10),(-18)],cert05,by norm_num,mom05⟩
  · have E:signQ s=![(-1),(1),(1),(-1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(-1),(1),(1),(-1)]:Fin 4 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(-1),(1),(1),(-1)]:Fin 4 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(-1),(1),(1),(-1)]:Fin 4 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
      · change signQ s 3=(![(-1),(1),(1),(-1)]:Fin 4 → ℚ) 3
        simp [signQ,S3] <;> decide +kernel
    rw [E]
    exact ⟨12,![(31),(-8),(8),(-14)],cert06,by norm_num,mom06⟩
  · have E:signQ s=![(-1),(1),(1),(1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(-1),(1),(1),(1)]:Fin 4 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(-1),(1),(1),(1)]:Fin 4 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(-1),(1),(1),(1)]:Fin 4 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
      · change signQ s 3=(![(-1),(1),(1),(1)]:Fin 4 → ℚ) 3
        simp [signQ,S3] <;> decide +kernel
    rw [E]
    exact ⟨66/5,![(31),(-8),(42/5),(-74/5)],cert07,by norm_num,mom07⟩
  · have E:signQ s=![(1),(-1),(-1),(-1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(1),(-1),(-1),(-1)]:Fin 4 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(1),(-1),(-1),(-1)]:Fin 4 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(1),(-1),(-1),(-1)]:Fin 4 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
      · change signQ s 3=(![(1),(-1),(-1),(-1)]:Fin 4 → ℚ) 3
        simp [signQ,S3] <;> decide +kernel
    rw [E]
    exact ⟨74/5,![(25),(-23/5),(49/5),(-94/5)],cert08,by norm_num,mom08⟩
  · have E:signQ s=![(1),(-1),(-1),(1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(1),(-1),(-1),(1)]:Fin 4 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(1),(-1),(-1),(1)]:Fin 4 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(1),(-1),(-1),(1)]:Fin 4 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
      · change signQ s 3=(![(1),(-1),(-1),(1)]:Fin 4 → ℚ) 3
        simp [signQ,S3] <;> decide +kernel
    rw [E]
    exact ⟨8,![(9),(-1),(5),(-10)],cert09,by norm_num,mom09⟩
  · have E:signQ s=![(1),(-1),(1),(-1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(1),(-1),(1),(-1)]:Fin 4 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(1),(-1),(1),(-1)]:Fin 4 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(1),(-1),(1),(-1)]:Fin 4 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
      · change signQ s 3=(![(1),(-1),(1),(-1)]:Fin 4 → ℚ) 3
        simp [signQ,S3] <;> decide +kernel
    rw [E]
    exact ⟨48/7,![(103/7),(-16/7),(34/7),(-66/7)],cert10,by norm_num,mom10⟩
  · have E:signQ s=![(1),(-1),(1),(1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(1),(-1),(1),(1)]:Fin 4 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(1),(-1),(1),(1)]:Fin 4 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(1),(-1),(1),(1)]:Fin 4 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
      · change signQ s 3=(![(1),(-1),(1),(1)]:Fin 4 → ℚ) 3
        simp [signQ,S3] <;> decide +kernel
    rw [E]
    exact ⟨6/5,![(1),(4/5),(4/5),(-2)],cert11,by norm_num,mom11⟩
  · have E:signQ s=![(1),(1),(-1),(-1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(1),(1),(-1),(-1)]:Fin 4 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(1),(1),(-1),(-1)]:Fin 4 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(1),(1),(-1),(-1)]:Fin 4 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
      · change signQ s 3=(![(1),(1),(-1),(-1)]:Fin 4 → ℚ) 3
        simp [signQ,S3] <;> decide +kernel
    rw [E]
    exact ⟨88/5,![(33),(-36/5),(58/5),(-108/5)],cert12,by norm_num,mom12⟩
  · have E:signQ s=![(1),(1),(-1),(1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(1),(1),(-1),(1)]:Fin 4 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(1),(1),(-1),(1)]:Fin 4 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(1),(1),(-1),(1)]:Fin 4 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
      · change signQ s 3=(![(1),(1),(-1),(1)]:Fin 4 → ℚ) 3
        simp [signQ,S3] <;> decide +kernel
    rw [E]
    exact ⟨54/5,![(17),(-18/5),(34/5),(-64/5)],cert13,by norm_num,mom13⟩
  · have E:signQ s=![(1),(1),(1),(-1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(1),(1),(1),(-1)]:Fin 4 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(1),(1),(1),(-1)]:Fin 4 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(1),(1),(1),(-1)]:Fin 4 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
      · change signQ s 3=(![(1),(1),(1),(-1)]:Fin 4 → ℚ) 3
        simp [signQ,S3] <;> decide +kernel
    rw [E]
    exact ⟨34/5,![(17),(-18/5),(24/5),(-44/5)],cert14,by norm_num,mom14⟩
  · have E:signQ s=![(1),(1),(1),(1)]:=by
      funext j
      fin_cases j
      · change signQ s 0=(![(1),(1),(1),(1)]:Fin 4 → ℚ) 0
        simp [signQ,S0] <;> decide +kernel
      · change signQ s 1=(![(1),(1),(1),(1)]:Fin 4 → ℚ) 1
        simp [signQ,S1] <;> decide +kernel
      · change signQ s 2=(![(1),(1),(1),(1)]:Fin 4 → ℚ) 2
        simp [signQ,S2] <;> decide +kernel
      · change signQ s 3=(![(1),(1),(1),(1)]:Fin 4 → ℚ) 3
        simp [signQ,S3] <;> decide +kernel
    rw [E]
    exact ⟨0,![(1),(0),(0),(0)],cert15,by norm_num,mom15⟩
theorem minval:sharpMinValue 5=2/3+(8/3:ℝ)/(5:ℝ)^3:=by norm_num [sharpMinValue]
theorem rigidity (q:Law (Ground 3 5))(hq:IsPI q (fun _=>1/3)):
    expect q coverage=sharpMinValue 5↔gridProb q=massN c (fun i=>(wQ i:ℝ)):=by
  rw [w_eq]
  exact FiniteMinimum5.rigidity q hq
theorem upper (q:Law (Ground 3 5))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (massN c (fun i=>(wQ i:ℝ)))≤ (1425:ℝ)*(expect q coverage-sharpMinValue 5):=by
  have E:=unique_finite_tv_upper (by decide:0 < 5) c c_inj roots root_eq wQ (8/3:ℚ) (114/5:ℚ) (by norm_num [minval]) certs q hq
  norm_num at E
  exact E
def witnessRoots:Fin 4 → Triple:=![(0,5,5),(1,1,1),(1,1,2),(1,2,2)]
def witnessPoint (i:Fin 4):SortedGrid 5:=tripleToGrid (witnessRoots i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
def witnessQ:Fin 4 → ℚ:=![(4/39),(5/39),(10/39),(20/39)]
def witnessWeight (i:Fin 4):ℝ:=(witnessQ i:ℝ)
def witnessSign:Fin 4 → Bool:=![(false),(true),(false),(false)]
theorem witness_moments:GridMoments (massN witnessPoint witnessWeight):=by
  intro j
  rw [massN_weighted_sum]
  fin_cases j <;> norm_num [witnessPoint,witnessRoots,witnessWeight,witnessQ,gridFeature,momentVector,
    toTriple_tripleToGrid,tripleS,tripleD,tripleC,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem witness_prod:(∑x,massN witnessPoint witnessWeight x*gridProd x)=(35/13:ℝ):=by
  rw [massN_weighted_sum]
  norm_num [witnessPoint,witnessRoots,witnessWeight,witnessQ,gridProd,toTriple_tripleToGrid,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem witness_reward (j:Fin 4):signReward c witnessSign (witnessPoint j)=(rewardQ roots (signQ witnessSign) (witnessRoots j):ℝ):=by
  rw [←show toTriple (witnessPoint j)=witnessRoots j by simp [witnessPoint,toTriple_tripleToGrid],rewardQ_cast c c_inj roots root_eq]
  simp_rw [signQ_cast,rewardR_sign]
theorem witness_score:(∑x,massN witnessPoint witnessWeight x*signReward c witnessSign x)=(-11/39:ℝ):=by
  rw [massN_weighted_sum]
  simp_rw [witness_reward,witnessWeight]
  have E:(∑i,witnessQ i*rewardQ roots (signQ witnessSign) (witnessRoots i))=(-11/39:ℚ):=by decide +kernel
  have F:((∑i,witnessQ i*rewardQ roots (signQ witnessSign) (witnessRoots i):ℚ):ℝ)=(-11/39:ℝ):=by rw [E];norm_num
  push_cast at F
  exact F
theorem baseline_score:(∑j,(wQ j:ℝ)*signReal (witnessSign j))=(-13/15:ℝ):=by
  have E:(∑j,wQ j*signQ witnessSign j)=(-13/15:ℚ):=by decide +kernel
  have F:((∑j,wQ j*signQ witnessSign j:ℚ):ℝ)=(-13/15:ℝ):=by rw [E];norm_num
  push_cast at F
  simpa only [signQ_cast] using F

theorem sharp:
    ∃q:Law (Ground 3 5),IsPI q (fun _=>1/3)∧expect q coverage-sharpMinValue 5=(1/4875:ℝ)∧
      tvDistance (gridProb q) (massN c (fun i=>(wQ i:ℝ)))=(1425:ℝ)*(expect q coverage-sharpMinValue 5):=by
  have N:∀i,0≤ witnessWeight i:=by intro i;fin_cases i <;> norm_num [witnessWeight,witnessQ]
  obtain ⟨q,hq,E⟩:=gridMoments_realize (by decide:1 < 5) (massN witnessPoint witnessWeight)
    (massN_nonneg witnessPoint witnessWeight N) witness_moments
  have P:=gridProd_gap (by decide:0 < 5) q hq
  rw [E,witness_prod] at P
  have G:expect q coverage-sharpMinValue 5=(1/4875:ℝ):=by rw [minval];norm_num at P ⊢;linarith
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
end MathProofs.CorrelationGapBlockGridReduction.FiniteMinTV5
