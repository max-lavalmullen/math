import MathProofs.CorrelationGapBlockMinimumUniqueFiniteBound
namespace MathProofs.CorrelationGapBlockGridReduction.FiniteMinTV11
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def roots:Fin 4 → Triple:=MathProofs.CorrelationGapBlockMinimumGrid.R2.roots 3
def c : Fin 4 → SortedGrid 11:=MathProofs.CorrelationGapBlockMinimumGrid.R2.point 3 (by decide)
def wQ:Fin 4 → ℚ:=![(5/93),(11/93),(11/31),(44/93)]
theorem c_inj:Function.Injective c:=by unfold c;exact MathProofs.CorrelationGapBlockMinimumGrid.R2.point_inj 3 (by decide)
theorem root_eq (i:Fin 4):toTriple (c i)=roots i:=by simp [c,roots,MathProofs.CorrelationGapBlockMinimumGrid.R2.point,toTriple_tripleToGrid]
theorem w_eq:(fun i=>(wQ i:ℝ))=MathProofs.CorrelationGapBlockMinimumGrid.R2.weight 3:=by funext i;fin_cases i <;> norm_num [wQ,MathProofs.CorrelationGapBlockMinimumGrid.R2.weight,MathProofs.CorrelationGapBlockMinimumGrid.R2.massnum,MathProofs.CorrelationGapBlockMinimumGrid.R2.massden] <;> ring
theorem cert00:rationalCert 11 roots ![(-1),(-1),(-1),(-1)] (258/17) ![(229351/527),(-14706/527),(12384/527),(-774/17)]:=by decide +kernel
theorem mom00:(∑j,(![(229351/527),(-14706/527),(12384/527),(-774/17)]:Fin 4 → ℚ) j*momentQ 11 j)≤ (∑j,wQ j*(![(-1),(-1),(-1),(-1)]:Fin 4 → ℚ) j)-(258/17)*(1199/31):=by decide +kernel
theorem cert01:rationalCert 11 roots ![(-1),(-1),(-1),(1)] (258/17) ![(252913/527),(-20078/527),(12248/527),(-740/17)]:=by decide +kernel
theorem mom01:(∑j,(![(252913/527),(-20078/527),(12248/527),(-740/17)]:Fin 4 → ℚ) j*momentQ 11 j)≤ (∑j,wQ j*(![(-1),(-1),(-1),(1)]:Fin 4 → ℚ) j)-(258/17)*(1199/31):=by decide +kernel
theorem cert02:rationalCert 11 roots ![(-1),(-1),(1),(-1)] (258/17) ![(168763/527),(-4269/1054),(25091/1054),(-842/17)]:=by decide +kernel
theorem mom02:(∑j,(![(168763/527),(-4269/1054),(25091/1054),(-842/17)]:Fin 4 → ℚ) j*momentQ 11 j)≤ (∑j,wQ j*(![(-1),(-1),(1),(-1)]:Fin 4 → ℚ) j)-(258/17)*(1199/31):=by decide +kernel
theorem cert03:rationalCert 11 roots ![(-1),(-1),(1),(1)] (258/17) ![(192325/527),(-15013/1054),(24819/1054),(-808/17)]:=by decide +kernel
theorem mom03:(∑j,(![(192325/527),(-15013/1054),(24819/1054),(-808/17)]:Fin 4 → ℚ) j*momentQ 11 j)≤ (∑j,wQ j*(![(-1),(-1),(1),(1)]:Fin 4 → ℚ) j)-(258/17)*(1199/31):=by decide +kernel
theorem cert04:rationalCert 11 roots ![(-1),(1),(-1),(-1)] (258/17) ![(267125/527),(-21846/527),(12350/527),(-740/17)]:=by decide +kernel
theorem mom04:(∑j,(![(267125/527),(-21846/527),(12350/527),(-740/17)]:Fin 4 → ℚ) j*momentQ 11 j)≤ (∑j,wQ j*(![(-1),(1),(-1),(-1)]:Fin 4 → ℚ) j)-(258/17)*(1199/31):=by decide +kernel
theorem cert05:rationalCert 11 roots ![(-1),(1),(-1),(1)] (258/17) ![(9377/17),(-878/17),(394/17),(-706/17)]:=by decide +kernel
theorem mom05:(∑j,(![(9377/17),(-878/17),(394/17),(-706/17)]:Fin 4 → ℚ) j*momentQ 11 j)≤ (∑j,wQ j*(![(-1),(1),(-1),(1)]:Fin 4 → ℚ) j)-(258/17)*(1199/31):=by decide +kernel
theorem cert06:rationalCert 11 roots ![(-1),(1),(1),(-1)] (258/17) ![(206537/527),(-18549/1054),(25023/1054),(-808/17)]:=by decide +kernel
theorem mom06:(∑j,(![(206537/527),(-18549/1054),(25023/1054),(-808/17)]:Fin 4 → ℚ) j*momentQ 11 j)≤ (∑j,wQ j*(![(-1),(1),(1),(-1)]:Fin 4 → ℚ) j)-(258/17)*(1199/31):=by decide +kernel
theorem cert07:rationalCert 11 roots ![(-1),(1),(1),(1)] (258/17) ![(230099/527),(-29293/1054),(24751/1054),(-774/17)]:=by decide +kernel
theorem mom07:(∑j,(![(230099/527),(-29293/1054),(24751/1054),(-774/17)]:Fin 4 → ℚ) j*momentQ 11 j)≤ (∑j,wQ j*(![(-1),(1),(1),(1)]:Fin 4 → ℚ) j)-(258/17)*(1199/31):=by decide +kernel
theorem cert08:rationalCert 11 roots ![(1),(-1),(-1),(-1)] (258/17) ![(229657/527),(-29531/1054),(24785/1054),(-774/17)]:=by decide +kernel
theorem mom08:(∑j,(![(229657/527),(-29531/1054),(24785/1054),(-774/17)]:Fin 4 → ℚ) j*momentQ 11 j)≤ (∑j,wQ j*(![(1),(-1),(-1),(-1)]:Fin 4 → ℚ) j)-(258/17)*(1199/31):=by decide +kernel
theorem cert09:rationalCert 11 roots ![(1),(-1),(-1),(1)] (258/17) ![(253219/527),(-40275/1054),(24513/1054),(-740/17)]:=by decide +kernel
theorem mom09:(∑j,(![(253219/527),(-40275/1054),(24513/1054),(-740/17)]:Fin 4 → ℚ) j*momentQ 11 j)≤ (∑j,wQ j*(![(1),(-1),(-1),(1)]:Fin 4 → ℚ) j)-(258/17)*(1199/31):=by decide +kernel
theorem cert10:rationalCert 11 roots ![(1),(-1),(1),(-1)] (258/17) ![(169069/527),(-2194/527),(12554/527),(-842/17)]:=by decide +kernel
theorem mom10:(∑j,(![(169069/527),(-2194/527),(12554/527),(-842/17)]:Fin 4 → ℚ) j*momentQ 11 j)≤ (∑j,wQ j*(![(1),(-1),(1),(-1)]:Fin 4 → ℚ) j)-(258/17)*(1199/31):=by decide +kernel
theorem cert11:rationalCert 11 roots ![(1),(-1),(1),(1)] (258/17) ![(192631/527),(-7566/527),(12418/527),(-808/17)]:=by decide +kernel
theorem mom11:(∑j,(![(192631/527),(-7566/527),(12418/527),(-808/17)]:Fin 4 → ℚ) j*momentQ 11 j)≤ (∑j,wQ j*(![(1),(-1),(1),(1)]:Fin 4 → ℚ) j)-(258/17)*(1199/31):=by decide +kernel
theorem cert12:rationalCert 11 roots ![(1),(1),(-1),(-1)] (258/17) ![(267431/527),(-43811/1054),(24717/1054),(-740/17)]:=by decide +kernel
theorem mom12:(∑j,(![(267431/527),(-43811/1054),(24717/1054),(-740/17)]:Fin 4 → ℚ) j*momentQ 11 j)≤ (∑j,wQ j*(![(1),(1),(-1),(-1)]:Fin 4 → ℚ) j)-(258/17)*(1199/31):=by decide +kernel
theorem cert13:rationalCert 11 roots ![(1),(1),(-1),(1)] (258/17) ![(290993/527),(-54555/1054),(24445/1054),(-706/17)]:=by decide +kernel
theorem mom13:(∑j,(![(290993/527),(-54555/1054),(24445/1054),(-706/17)]:Fin 4 → ℚ) j*momentQ 11 j)≤ (∑j,wQ j*(![(1),(1),(-1),(1)]:Fin 4 → ℚ) j)-(258/17)*(1199/31):=by decide +kernel
theorem cert14:rationalCert 11 roots ![(1),(1),(1),(-1)] (258/17) ![(206843/527),(-9334/527),(12520/527),(-808/17)]:=by decide +kernel
theorem mom14:(∑j,(![(206843/527),(-9334/527),(12520/527),(-808/17)]:Fin 4 → ℚ) j*momentQ 11 j)≤ (∑j,wQ j*(![(1),(1),(1),(-1)]:Fin 4 → ℚ) j)-(258/17)*(1199/31):=by decide +kernel
theorem cert15:rationalCert 11 roots ![(1),(1),(1),(1)] (258/17) ![(230405/527),(-14706/527),(12384/527),(-774/17)]:=by decide +kernel
theorem mom15:(∑j,(![(230405/527),(-14706/527),(12384/527),(-774/17)]:Fin 4 → ℚ) j*momentQ 11 j)≤ (∑j,wQ j*(![(1),(1),(1),(1)]:Fin 4 → ℚ) j)-(258/17)*(1199/31):=by decide +kernel
theorem certs (s:Fin 4 → Bool):∃k:ℚ,∃a:Fin 4 → ℚ,rationalCert 11 roots (signQ s) k a∧k≤ (258/17:ℚ)∧
    (∑j,a j*momentQ 11 j)≤ (∑j,wQ j*signQ s j)-k*(1199/31:ℚ):=by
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
    exact ⟨258/17,![(229351/527),(-14706/527),(12384/527),(-774/17)],cert00,by norm_num,mom00⟩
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
    exact ⟨258/17,![(252913/527),(-20078/527),(12248/527),(-740/17)],cert01,by norm_num,mom01⟩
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
    exact ⟨258/17,![(168763/527),(-4269/1054),(25091/1054),(-842/17)],cert02,by norm_num,mom02⟩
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
    exact ⟨258/17,![(192325/527),(-15013/1054),(24819/1054),(-808/17)],cert03,by norm_num,mom03⟩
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
    exact ⟨258/17,![(267125/527),(-21846/527),(12350/527),(-740/17)],cert04,by norm_num,mom04⟩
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
    exact ⟨258/17,![(9377/17),(-878/17),(394/17),(-706/17)],cert05,by norm_num,mom05⟩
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
    exact ⟨258/17,![(206537/527),(-18549/1054),(25023/1054),(-808/17)],cert06,by norm_num,mom06⟩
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
    exact ⟨258/17,![(230099/527),(-29293/1054),(24751/1054),(-774/17)],cert07,by norm_num,mom07⟩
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
    exact ⟨258/17,![(229657/527),(-29531/1054),(24785/1054),(-774/17)],cert08,by norm_num,mom08⟩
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
    exact ⟨258/17,![(253219/527),(-40275/1054),(24513/1054),(-740/17)],cert09,by norm_num,mom09⟩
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
    exact ⟨258/17,![(169069/527),(-2194/527),(12554/527),(-842/17)],cert10,by norm_num,mom10⟩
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
    exact ⟨258/17,![(192631/527),(-7566/527),(12418/527),(-808/17)],cert11,by norm_num,mom11⟩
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
    exact ⟨258/17,![(267431/527),(-43811/1054),(24717/1054),(-740/17)],cert12,by norm_num,mom12⟩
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
    exact ⟨258/17,![(290993/527),(-54555/1054),(24445/1054),(-706/17)],cert13,by norm_num,mom13⟩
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
    exact ⟨258/17,![(206843/527),(-9334/527),(12520/527),(-808/17)],cert14,by norm_num,mom14⟩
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
    exact ⟨258/17,![(230405/527),(-14706/527),(12384/527),(-774/17)],cert15,by norm_num,mom15⟩
theorem minval:sharpMinValue 11=2/3+(1199/31:ℝ)/(11:ℝ)^3:=by norm_num [sharpMinValue]
theorem rigidity (q:Law (Ground 3 11))(hq:IsPI q (fun _=>1/3)):
    expect q coverage=sharpMinValue 11↔gridProb q=massN c (fun i=>(wQ i:ℝ)):=by
  rw [w_eq]
  exact MathProofs.CorrelationGapBlockMinimumGrid.R2.residue_rigidity 3 (by decide) q hq
theorem upper (q:Law (Ground 3 11))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (massN c (fun i=>(wQ i:ℝ)))≤ (171699/17:ℝ)*(expect q coverage-sharpMinValue 11):=by
  have E:=unique_finite_tv_upper (by decide:0 < 11) c c_inj roots root_eq wQ (1199/31:ℚ) (258/17:ℚ) (by norm_num [minval]) certs q hq
  norm_num at E
  exact E
def witnessRoots:Fin 5 → Triple:=![(0,11,11),(3,3,3),(3,3,4),(3,4,4),(0,10,10)]
def witnessPoint (i:Fin 5):SortedGrid 11:=tripleToGrid (witnessRoots i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
def witnessQ:Fin 5 → ℚ:=![(19/465),(409/1860),(99/620),(349/620),(1/60)]
def witnessWeight (i:Fin 5):ℝ:=(witnessQ i:ℝ)
def witnessSign:Fin 4 → Bool:=![(false),(true),(false),(true)]
theorem witness_moments:GridMoments (massN witnessPoint witnessWeight):=by
  intro j
  rw [massN_weighted_sum]
  fin_cases j <;> norm_num [witnessPoint,witnessRoots,witnessWeight,witnessQ,gridFeature,momentVector,
    toTriple_tripleToGrid,tripleS,tripleD,tripleC,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem witness_prod:(∑x,massN witnessPoint witnessWeight x*gridProd x)=(23997/620:ℝ):=by
  rw [massN_weighted_sum]
  norm_num [witnessPoint,witnessRoots,witnessWeight,witnessQ,gridProd,toTriple_tripleToGrid,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem witness_reward (j:Fin 5):signReward c witnessSign (witnessPoint j)=(rewardQ roots (signQ witnessSign) (witnessRoots j):ℝ):=by
  rw [←show toTriple (witnessPoint j)=witnessRoots j by simp [witnessPoint,toTriple_tripleToGrid],rewardQ_cast c c_inj roots root_eq]
  simp_rw [signQ_cast,rewardR_sign]
theorem witness_score:(∑x,massN witnessPoint witnessWeight x*signReward c witnessSign x)=(557/930:ℝ):=by
  rw [massN_weighted_sum]
  simp_rw [witness_reward,witnessWeight]
  have E:(∑i,witnessQ i*rewardQ roots (signQ witnessSign) (witnessRoots i))=(557/930:ℚ):=by decide +kernel
  have F:((∑i,witnessQ i*rewardQ roots (signQ witnessSign) (witnessRoots i):ℚ):ℝ)=(557/930:ℝ):=by rw [E];norm_num
  push_cast at F
  exact F
theorem baseline_score:(∑j,(wQ j:ℝ)*signReal (witnessSign j))=(17/93:ℝ):=by
  have E:(∑j,wQ j*signQ witnessSign j)=(17/93:ℚ):=by decide +kernel
  have F:((∑j,wQ j*signQ witnessSign j:ℚ):ℝ)=(17/93:ℝ):=by rw [E];norm_num
  push_cast at F
  simpa only [signQ_cast] using F

theorem sharp:
    ∃q:Law (Ground 3 11),IsPI q (fun _=>1/3)∧expect q coverage-sharpMinValue 11=(17/825220:ℝ)∧
      tvDistance (gridProb q) (massN c (fun i=>(wQ i:ℝ)))=(171699/17:ℝ)*(expect q coverage-sharpMinValue 11):=by
  have N:∀i,0≤ witnessWeight i:=by intro i;fin_cases i <;> norm_num [witnessWeight,witnessQ]
  obtain ⟨q,hq,E⟩:=gridMoments_realize (by decide:1 < 11) (massN witnessPoint witnessWeight)
    (massN_nonneg witnessPoint witnessWeight N) witness_moments
  have P:=gridProd_gap (by decide:0 < 11) q hq
  rw [E,witness_prod] at P
  have G:expect q coverage-sharpMinValue 11=(17/825220:ℝ):=by rw [minval];norm_num at P ⊢;linarith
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
end MathProofs.CorrelationGapBlockGridReduction.FiniteMinTV11
