import MathProofs.CorrelationGapBlockCertificateBridge
import MathProofs.CorrelationGapBlockExcludedFiniteCheck
import MathProofs.CorrelationGapBlockPolynomialNeighbors
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly
noncomputable section
set_option maxHeartbeats 1500000
def eval0 (p:ZP):ℤ:=p.headD 0
theorem evaluate_zero (p:ZP):evaluate p 0=↑(eval0 p):=by cases p <;> simp [evaluate,eval0]
def constCoeff (a b c d e:ℤ):PCoeff:=⟨const a,const b,const c,const d,const e⟩
theorem eval_constCoeff (a b c d e:ℤ)(n:ℝ):evalCoeff (constCoeff a b c d e) n=integerCoeff a b c d e:=by simp [evalCoeff,constCoeff,integerCoeff,eval_const]
theorem evalCoeff_zero (p:PCoeff):evalCoeff p 0=integerCoeff (eval0 p.a) (eval0 p.b) (eval0 p.c) (eval0 p.d) (eval0 p.e):=by
  simp [evalCoeff,integerCoeff,evaluate_zero]
theorem finitePoly_grid {Q:PCoeff}{L:ℕ}{pr:List PT}{roots:List Triple}
    (hs:2*eval0 Q.c-eval0 Q.d < 0)
    (H:excludedFiniteCheck L (eval0 Q.a) (eval0 Q.b) (eval0 Q.c) (eval0 Q.d) (eval0 Q.e) roots)
    (N:pNeighborCheck Q (const L) pr=true)
    (Hr:∀y∈pr,∃a∈roots,evalPT y 0=castTriple a)
    (Hp:∀a∈roots,∃y∈pr,evalPT y 0=castTriple a)
    (HS:∀a∈roots,a.1≤a.2.1∧a.2.1≤a.2.2)
    (i j k:ℕ)(I:i≤L)(J:j≤L)(K:k≤L)(F:¬forbiddenTypes roots (i,j,k)):
    0≤(evalCoeff Q 0).R i j k:=by
  rw [evalCoeff_zero]
  apply excludedFiniteCheck_grid L _ _ _ _ _ roots hs H _ i j k I J K F
  intro i j k ij jk hk N' near
  rw [←evalCoeff_zero]
  exact pNeighbor_grid (by norm_num) N (by simp [eval_const]) roots Hr Hp HS i j k ij jk hk N' near
#print axioms finitePoly_grid
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly
