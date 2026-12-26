import MathProofs.CorrelationGapBlockCertificateCramer
import MathProofs.CorrelationGapBlockPolynomialGridCert
import MathProofs.CorrelationGapBlockCramerStability
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly
open Matrix
open Finset
noncomputable section
set_option maxHeartbeats 1500000

def pSign (b:Bool):ℤ:=if b then 1 else -1
def pSum4 (f:Fin 4→ZP):ZP:=add (add (add (f 0) (f 1)) (f 2)) (f 3)
theorem eval_pSum4 (f:Fin 4→ZP)(n:ℝ):evaluate (pSum4 f) n=∑i,evaluate (f i) n:=by
  simp [pSum4,eval_add,Fin.sum_univ_succ];ring
theorem cast_pSign (b:Bool):(pSign b:ℤ)=pSign b:=rfl
theorem eval_sign (b:Bool):(pSign b:ℝ)=signReal b:=by cases b <;> norm_num [pSign,signReal]
def pSigned (A:Fin 4→Fin 4→ZP)(b:Fin 4→ZP)(σ:Fin 4→Bool):ZP:=
  pSum4 (fun i=>scale (pSign (σ i)) (pCramer A b i))
def pUnit (k:Fin 4)(i:Fin 4):ZP:=const (if i=k then 1 else 0)
def pSignedCoeff (A:Fin 4→Fin 4→ZP)(σ:Fin 4→Bool)(k:Fin 4):ZP:=
  add (if k=0 then pDet4 A else const 0) (pSigned A (pUnit k) σ)
def pNormNum (A:Fin 4→Fin 4→ZP)(b:Fin 4→ZP)(σ:Fin 4→Bool):ZP:=
  add (pDet4 A) (pSigned A b σ)
def pComparison (p:PCoeff)(A:Fin 4→Fin 4→ZP)(B Pstar:ZP)(σ:Fin 4→Bool):PCoeff:=
  ⟨sub (mul B p.a) (mul Pstar (pSignedCoeff A σ 0)),
   sub (mul B p.b) (mul Pstar (pSignedCoeff A σ 1)),
   sub (mul B p.c) (mul Pstar (pSignedCoeff A σ 2)),
   sub (mul B p.d) (mul Pstar (pSignedCoeff A σ 3)),
   mul B p.e⟩
theorem eval_pSigned (A:Fin 4→Fin 4→ZP)(b:Fin 4→ZP)(σ:Fin 4→Bool)(n:ℝ):
    evaluate (pSigned A b σ) n=∑i,signReal (σ i)*Matrix.cramer (evalMat A n)ᵀ (fun k=>evaluate (b k) n) i:=by
  simp [pSigned,eval_pSum4,eval_scale,eval_sign,eval_pCramer]
theorem eval_pUnit (k:Fin 4)(n:ℝ):(fun i=>evaluate (pUnit k i) n)=(Pi.single k (1:ℝ)):=by
  funext i;by_cases H:i=k <;> simp [pUnit,eval_const,Pi.single_apply,H]
theorem eval_pSignedCoeff (A:Fin 4→Fin 4→ZP)(σ:Fin 4→Bool)(k:Fin 4)(n:ℝ):
    evaluate (pSignedCoeff A σ k) n=
      (if k=0 then (evalMat A n).det else 0)+∑i,signReal (σ i)*Matrix.cramer (evalMat A n)ᵀ (Pi.single k 1) i:=by
  unfold pSignedCoeff
  rw [eval_add,eval_pSigned,eval_pUnit]
  by_cases H:k=0 <;> simp [H,eval_pDet4,eval_const]
theorem eval_pNormNum (A:Fin 4→Fin 4→ZP)(b:Fin 4→ZP)(σ:Fin 4→Bool)(n:ℝ):
    evaluate (pNormNum A b σ) n=(evalMat A n).det+∑i,signReal (σ i)*Matrix.cramer (evalMat A n)ᵀ (fun k=>evaluate (b k) n) i:=by
  rw [pNormNum,eval_add,eval_pDet4,eval_pSigned]
theorem signed_linear_decomp (M:Matrix (Fin 4) (Fin 4) ℝ)(σ:Fin 4→Bool)(b:Fin 4→ℝ):
    ∑i,signReal (σ i)*Matrix.cramer Mᵀ b i=
      ∑k,b k*(∑i,signReal (σ i)*Matrix.cramer Mᵀ (Pi.single k 1) i):=by
  have E:b=∑k,b k • (Pi.single k (1:ℝ) : Fin 4→ℝ):=by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul]
  conv_lhs => rw [E]
  simp_rw [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro i _
  ring
theorem eval_pComparison (p:PCoeff)(A:Fin 4→Fin 4→ZP)(B Pstar:ZP)(σ:Fin 4→Bool)(n i j k:ℝ):
    (evalCoeff (pComparison p A B Pstar σ) n).R i j k=
      evaluate B n*(evalCoeff p n).R i j k-
        evaluate Pstar n*((evalMat A n).det+
          ∑v,signReal (σ v)*Matrix.cramer (evalMat A n)ᵀ
            ![1,i+j+k,i^2+j^2+k^2,i*j+j*k+k*i] v):=by
  rw [signed_linear_decomp]
  simp [pComparison,evalCoeff,Coeff.R,poly,eval_sub,eval_mul,eval_pSignedCoeff,Fin.sum_univ_succ]
  ring
#print axioms eval_pComparison
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly
