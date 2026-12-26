import MathProofs.CorrelationGapBlockMinimumUniqueFiniteBound
namespace MathProofs.CorrelationGapBlockGridReduction.FiniteMinTV6
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def roots:Fin 4 → Triple:=MathProofs.CorrelationGapBlockMinimumGrid.R0.roots 2
def c : Fin 4 → SortedGrid 6:=MathProofs.CorrelationGapBlockMinimumGrid.R0.point 2 (by decide)
def wQ:Fin 4 → ℚ:=![(0),(2/21),(4/7),(1/3)]
theorem c_inj:Function.Injective c:=by unfold c;exact MathProofs.CorrelationGapBlockMinimumGrid.R0.point_inj 2 (by decide)
theorem root_eq (i:Fin 4):toTriple (c i)=roots i:=by simp [c,roots,MathProofs.CorrelationGapBlockMinimumGrid.R0.point,toTriple_tripleToGrid]
theorem w_eq:(fun i=>(wQ i:ℝ))=MathProofs.CorrelationGapBlockMinimumGrid.R0.weight 2:=by funext i;fin_cases i <;> norm_num [wQ,MathProofs.CorrelationGapBlockMinimumGrid.R0.weight,MathProofs.CorrelationGapBlockMinimumGrid.R0.massnum,MathProofs.CorrelationGapBlockMinimumGrid.R0.massden] <;> ring
theorem cert00:rationalCert 6 roots ![(-1),(-1),(-1),(-1)] (140/17) ![(1549/51),(-880/153),(320/51),(-1760/153)]:=by decide +kernel
theorem mom00:(∑j,(![(1549/51),(-880/153),(320/51),(-1760/153)]:Fin 4 → ℚ) j*momentQ 6 j)≤ (∑j,wQ j*(![(-1),(-1),(-1),(-1)]:Fin 4 → ℚ) j)-(140/17)*(104/21):=by decide +kernel
theorem cert01:rationalCert 6 roots ![(-1),(-1),(-1),(1)] (140/17) ![(385/17),(-71/17),(101/17),(-379/34)]:=by decide +kernel
theorem mom01:(∑j,(![(385/17),(-71/17),(101/17),(-379/34)]:Fin 4 → ℚ) j*momentQ 6 j)≤ (∑j,wQ j*(![(-1),(-1),(-1),(1)]:Fin 4 → ℚ) j)-(140/17)*(104/21):=by decide +kernel
theorem cert02:rationalCert 6 roots ![(-1),(-1),(1),(-1)] (140/17) ![(14923/357),(-8404/1071),(2342/357),(-12524/1071)]:=by decide +kernel
theorem mom02:(∑j,(![(14923/357),(-8404/1071),(2342/357),(-12524/1071)]:Fin 4 → ℚ) j*momentQ 6 j)≤ (∑j,wQ j*(![(-1),(-1),(1),(-1)]:Fin 4 → ℚ) j)-(140/17)*(104/21):=by decide +kernel
theorem cert03:rationalCert 6 roots ![(-1),(-1),(1),(1)] (140/17) ![(4181/119),(-2365/357),(741/119),(-4016/357)]:=by decide +kernel
theorem mom03:(∑j,(![(4181/119),(-2365/357),(741/119),(-4016/357)]:Fin 4 → ℚ) j*momentQ 6 j)≤ (∑j,wQ j*(![(-1),(-1),(1),(1)]:Fin 4 → ℚ) j)-(140/17)*(104/21):=by decide +kernel
theorem cert04:rationalCert 6 roots ![(-1),(1),(-1),(-1)] (140/17) ![(3919/119),(-2375/357),(2257/357),(-577/51)]:=by decide +kernel
theorem mom04:(∑j,(![(3919/119),(-2375/357),(2257/357),(-577/51)]:Fin 4 → ℚ) j*momentQ 6 j)≤ (∑j,wQ j*(![(-1),(1),(-1),(-1)]:Fin 4 → ℚ) j)-(140/17)*(104/21):=by decide +kernel
theorem cert05:rationalCert 6 roots ![(-1),(1),(-1),(1)] (140/17) ![(2967/119),(-1780/357),(2138/357),(-560/51)]:=by decide +kernel
theorem mom05:(∑j,(![(2967/119),(-1780/357),(2138/357),(-560/51)]:Fin 4 → ℚ) j*momentQ 6 j)≤ (∑j,wQ j*(![(-1),(1),(-1),(1)]:Fin 4 → ℚ) j)-(140/17)*(104/21):=by decide +kernel
theorem cert06:rationalCert 6 roots ![(-1),(1),(1),(-1)] (140/17) ![(793/17),(-485/51),(337/51),(-577/51)]:=by decide +kernel
theorem mom06:(∑j,(![(793/17),(-485/51),(337/51),(-577/51)]:Fin 4 → ℚ) j*momentQ 6 j)≤ (∑j,wQ j*(![(-1),(1),(1),(-1)]:Fin 4 → ℚ) j)-(140/17)*(104/21):=by decide +kernel
theorem cert07:rationalCert 6 roots ![(-1),(1),(1),(1)] (140/17) ![(657/17),(-400/51),(320/51),(-560/51)]:=by decide +kernel
theorem mom07:(∑j,(![(657/17),(-400/51),(320/51),(-560/51)]:Fin 4 → ℚ) j*momentQ 6 j)≤ (∑j,wQ j*(![(-1),(1),(1),(1)]:Fin 4 → ℚ) j)-(140/17)*(104/21):=by decide +kernel
theorem cert08:rationalCert 6 roots ![(1),(-1),(-1),(-1)] (140/17) ![(1141/51),(-472/153),(320/51),(-1862/153)]:=by decide +kernel
theorem mom08:(∑j,(![(1141/51),(-472/153),(320/51),(-1862/153)]:Fin 4 → ℚ) j*momentQ 6 j)≤ (∑j,wQ j*(![(1),(-1),(-1),(-1)]:Fin 4 → ℚ) j)-(140/17)*(104/21):=by decide +kernel
theorem cert09:rationalCert 6 roots ![(1),(-1),(-1),(1)] (140/17) ![(267/17),(-95/51),(101/17),(-598/51)]:=by decide +kernel
theorem mom09:(∑j,(![(267/17),(-95/51),(101/17),(-598/51)]:Fin 4 → ℚ) j*momentQ 6 j)≤ (∑j,wQ j*(![(1),(-1),(-1),(1)]:Fin 4 → ℚ) j)-(140/17)*(104/21):=by decide +kernel
theorem cert10:rationalCert 6 roots ![(1),(-1),(1),(-1)] (140/17) ![(12067/357),(-5548/1071),(2342/357),(-13238/1071)]:=by decide +kernel
theorem mom10:(∑j,(![(12067/357),(-5548/1071),(2342/357),(-13238/1071)]:Fin 4 → ℚ) j*momentQ 6 j)≤ (∑j,wQ j*(![(1),(-1),(1),(-1)]:Fin 4 → ℚ) j)-(140/17)*(104/21):=by decide +kernel
theorem cert11:rationalCert 6 roots ![(1),(-1),(1),(1)] (140/17) ![(3229/119),(-471/119),(741/119),(-1418/119)]:=by decide +kernel
theorem mom11:(∑j,(![(3229/119),(-471/119),(741/119),(-1418/119)]:Fin 4 → ℚ) j*momentQ 6 j)≤ (∑j,wQ j*(![(1),(-1),(1),(1)]:Fin 4 → ℚ) j)-(140/17)*(104/21):=by decide +kernel
theorem cert12:rationalCert 6 roots ![(1),(1),(-1),(-1)] (140/17) ![(9857/357),(-5225/1071),(2257/357),(-12592/1071)]:=by decide +kernel
theorem mom12:(∑j,(![(9857/357),(-5225/1071),(2257/357),(-12592/1071)]:Fin 4 → ℚ) j*momentQ 6 j)≤ (∑j,wQ j*(![(1),(1),(-1),(-1)]:Fin 4 → ℚ) j)-(140/17)*(104/21):=by decide +kernel
theorem cert13:rationalCert 6 roots ![(1),(1),(-1),(1)] (140/17) ![(7477/357),(-3916/1071),(2138/357),(-12116/1071)]:=by decide +kernel
theorem mom13:(∑j,(![(7477/357),(-3916/1071),(2138/357),(-12116/1071)]:Fin 4 → ℚ) j*momentQ 6 j)≤ (∑j,wQ j*(![(1),(1),(-1),(1)]:Fin 4 → ℚ) j)-(140/17)*(104/21):=by decide +kernel
theorem cert14:rationalCert 6 roots ![(1),(1),(1),(-1)] (140/17) ![(1991/51),(-1067/153),(337/51),(-1828/153)]:=by decide +kernel
theorem mom14:(∑j,(![(1991/51),(-1067/153),(337/51),(-1828/153)]:Fin 4 → ℚ) j*momentQ 6 j)≤ (∑j,wQ j*(![(1),(1),(1),(-1)]:Fin 4 → ℚ) j)-(140/17)*(104/21):=by decide +kernel
theorem cert15:rationalCert 6 roots ![(1),(1),(1),(1)] (140/17) ![(1651/51),(-880/153),(320/51),(-1760/153)]:=by decide +kernel
theorem mom15:(∑j,(![(1651/51),(-880/153),(320/51),(-1760/153)]:Fin 4 → ℚ) j*momentQ 6 j)≤ (∑j,wQ j*(![(1),(1),(1),(1)]:Fin 4 → ℚ) j)-(140/17)*(104/21):=by decide +kernel
theorem certs (s:Fin 4 → Bool):∃k:ℚ,∃a:Fin 4 → ℚ,rationalCert 6 roots (signQ s) k a∧k≤ (140/17:ℚ)∧
    (∑j,a j*momentQ 6 j)≤ (∑j,wQ j*signQ s j)-k*(104/21:ℚ):=by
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
    exact ⟨140/17,![(1549/51),(-880/153),(320/51),(-1760/153)],cert00,by norm_num,mom00⟩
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
    exact ⟨140/17,![(385/17),(-71/17),(101/17),(-379/34)],cert01,by norm_num,mom01⟩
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
    exact ⟨140/17,![(14923/357),(-8404/1071),(2342/357),(-12524/1071)],cert02,by norm_num,mom02⟩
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
    exact ⟨140/17,![(4181/119),(-2365/357),(741/119),(-4016/357)],cert03,by norm_num,mom03⟩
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
    exact ⟨140/17,![(3919/119),(-2375/357),(2257/357),(-577/51)],cert04,by norm_num,mom04⟩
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
    exact ⟨140/17,![(2967/119),(-1780/357),(2138/357),(-560/51)],cert05,by norm_num,mom05⟩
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
    exact ⟨140/17,![(793/17),(-485/51),(337/51),(-577/51)],cert06,by norm_num,mom06⟩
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
    exact ⟨140/17,![(657/17),(-400/51),(320/51),(-560/51)],cert07,by norm_num,mom07⟩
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
    exact ⟨140/17,![(1141/51),(-472/153),(320/51),(-1862/153)],cert08,by norm_num,mom08⟩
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
    exact ⟨140/17,![(267/17),(-95/51),(101/17),(-598/51)],cert09,by norm_num,mom09⟩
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
    exact ⟨140/17,![(12067/357),(-5548/1071),(2342/357),(-13238/1071)],cert10,by norm_num,mom10⟩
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
    exact ⟨140/17,![(3229/119),(-471/119),(741/119),(-1418/119)],cert11,by norm_num,mom11⟩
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
    exact ⟨140/17,![(9857/357),(-5225/1071),(2257/357),(-12592/1071)],cert12,by norm_num,mom12⟩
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
    exact ⟨140/17,![(7477/357),(-3916/1071),(2138/357),(-12116/1071)],cert13,by norm_num,mom13⟩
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
    exact ⟨140/17,![(1991/51),(-1067/153),(337/51),(-1828/153)],cert14,by norm_num,mom14⟩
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
    exact ⟨140/17,![(1651/51),(-880/153),(320/51),(-1760/153)],cert15,by norm_num,mom15⟩
theorem minval:sharpMinValue 6=2/3+(104/21:ℝ)/(6:ℝ)^3:=by norm_num [sharpMinValue]
theorem rigidity (q:Law (Ground 3 6))(hq:IsPI q (fun _=>1/3)):
    expect q coverage=sharpMinValue 6↔gridProb q=massN c (fun i=>(wQ i:ℝ)):=by
  rw [w_eq]
  exact MathProofs.CorrelationGapBlockMinimumGrid.R0.residue_rigidity 2 (by decide) q hq
theorem upper (q:Law (Ground 3 6))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (massN c (fun i=>(wQ i:ℝ)))≤ (15120/17:ℝ)*(expect q coverage-sharpMinValue 6):=by
  have E:=unique_finite_tv_upper (by decide:0 < 6) c c_inj roots root_eq wQ (104/21:ℚ) (140/17:ℚ) (by norm_num [minval]) certs q hq
  norm_num at E
  exact E
def witnessRoots:Fin 5 → Triple:=![(0,5,5),(0,6,6),(1,2,2),(2,2,2),(1,1,1)]
def witnessPoint (i:Fin 5):SortedGrid 6:=tripleToGrid (witnessRoots i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
def witnessQ:Fin 5 → ℚ:=![(1/17),(1/17),(7/17),(7/17),(1/17)]
def witnessWeight (i:Fin 5):ℝ:=(witnessQ i:ℝ)
def witnessSign:Fin 4 → Bool:=![(true),(false),(false),(true)]
theorem witness_moments:GridMoments (massN witnessPoint witnessWeight):=by
  intro j
  rw [massN_weighted_sum]
  fin_cases j <;> norm_num [witnessPoint,witnessRoots,witnessWeight,witnessQ,gridFeature,momentVector,
    toTriple_tripleToGrid,tripleS,tripleD,tripleC,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem witness_prod:(∑x,massN witnessPoint witnessWeight x*gridProd x)=(5:ℝ):=by
  rw [massN_weighted_sum]
  norm_num [witnessPoint,witnessRoots,witnessWeight,witnessQ,gridProd,toTriple_tripleToGrid,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem witness_reward (j:Fin 5):signReward c witnessSign (witnessPoint j)=(rewardQ roots (signQ witnessSign) (witnessRoots j):ℝ):=by
  rw [←show toTriple (witnessPoint j)=witnessRoots j by simp [witnessPoint,toTriple_tripleToGrid],rewardQ_cast c c_inj roots root_eq]
  simp_rw [signQ_cast,rewardR_sign]
theorem witness_score:(∑x,massN witnessPoint witnessWeight x*signReward c witnessSign x)=(1/17:ℝ):=by
  rw [massN_weighted_sum]
  simp_rw [witness_reward,witnessWeight]
  have E:(∑i,witnessQ i*rewardQ roots (signQ witnessSign) (witnessRoots i))=(1/17:ℚ):=by decide +kernel
  have F:((∑i,witnessQ i*rewardQ roots (signQ witnessSign) (witnessRoots i):ℚ):ℝ)=(1/17:ℝ):=by rw [E];norm_num
  push_cast at F
  exact F
theorem baseline_score:(∑j,(wQ j:ℝ)*signReal (witnessSign j))=(-1/3:ℝ):=by
  have E:(∑j,wQ j*signQ witnessSign j)=(-1/3:ℚ):=by decide +kernel
  have F:((∑j,wQ j*signQ witnessSign j:ℚ):ℝ)=(-1/3:ℝ):=by rw [E];norm_num
  push_cast at F
  simpa only [signQ_cast] using F

theorem sharp:
    ∃q:Law (Ground 3 6),IsPI q (fun _=>1/3)∧expect q coverage-sharpMinValue 6=(1/4536:ℝ)∧
      tvDistance (gridProb q) (massN c (fun i=>(wQ i:ℝ)))=(15120/17:ℝ)*(expect q coverage-sharpMinValue 6):=by
  have N:∀i,0≤ witnessWeight i:=by intro i;fin_cases i <;> norm_num [witnessWeight,witnessQ]
  obtain ⟨q,hq,E⟩:=gridMoments_realize (by decide:1 < 6) (massN witnessPoint witnessWeight)
    (massN_nonneg witnessPoint witnessWeight N) witness_moments
  have P:=gridProd_gap (by decide:0 < 6) q hq
  rw [E,witness_prod] at P
  have G:expect q coverage-sharpMinValue 6=(1/4536:ℝ):=by rw [minval];norm_num at P ⊢;linarith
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
end MathProofs.CorrelationGapBlockGridReduction.FiniteMinTV6
