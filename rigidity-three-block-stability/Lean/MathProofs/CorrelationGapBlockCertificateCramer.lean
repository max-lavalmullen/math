import MathProofs.CorrelationGapBlockCertificatePolynomial
import MathProofs.CorrelationGapBlockGridMatrix
import Mathlib.LinearAlgebra.Matrix.Adjugate
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly
open Matrix
noncomputable section
set_option maxHeartbeats 1500000

def pFeature (i j k:ZP):Fin 4→ZP:=
  ![const 1,add (add i j) k,add (add (sq i) (sq j)) (sq k),add (add (mul i j) (mul j k)) (mul k i)]
def evalMat (A:Fin 4→Fin 4→ZP)(n:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=fun i j=>evaluate (A i j) n
def pMinor (a b c d e f g h i:ZP):ZP:=
  add (sub (mul a (sub (mul e i) (mul f h))) (mul b (sub (mul d i) (mul f g)))) (mul c (sub (mul d h) (mul e g)))
theorem eval_pMinor (a b c d e f g h i:ZP)(n:ℝ):
    evaluate (pMinor a b c d e f g h i) n=
      evaluate a n*(evaluate e n*evaluate i n-evaluate f n*evaluate h n)-
      evaluate b n*(evaluate d n*evaluate i n-evaluate f n*evaluate g n)+
      evaluate c n*(evaluate d n*evaluate h n-evaluate e n*evaluate g n):=by
  simp [pMinor,eval_add,eval_sub,eval_mul]
def pDet4 (A:Fin 4→Fin 4→ZP):ZP:=
  sub (add (sub
    (mul (A 0 0) (pMinor (A 1 1) (A 1 2) (A 1 3) (A 2 1) (A 2 2) (A 2 3) (A 3 1) (A 3 2) (A 3 3)))
    (mul (A 0 1) (pMinor (A 1 0) (A 1 2) (A 1 3) (A 2 0) (A 2 2) (A 2 3) (A 3 0) (A 3 2) (A 3 3))))
    (mul (A 0 2) (pMinor (A 1 0) (A 1 1) (A 1 3) (A 2 0) (A 2 1) (A 2 3) (A 3 0) (A 3 1) (A 3 3))))
    (mul (A 0 3) (pMinor (A 1 0) (A 1 1) (A 1 2) (A 2 0) (A 2 1) (A 2 2) (A 3 0) (A 3 1) (A 3 2)))
theorem eval_pDet4 (A:Fin 4→Fin 4→ZP)(n:ℝ):evaluate (pDet4 A) n=(evalMat A n).det:=by
  rw [det4]
  simp [evalMat,pDet4,eval_sub,eval_add,eval_mul,eval_pMinor]
def pUpdateRow (A:Fin 4→Fin 4→ZP)(i:Fin 4)(b:Fin 4→ZP):Fin 4→Fin 4→ZP:=fun k j=>if k=i then b j else A k j
theorem eval_pUpdateRow (A:Fin 4→Fin 4→ZP)(i:Fin 4)(b:Fin 4→ZP)(n:ℝ):
    evalMat (pUpdateRow A i b) n=Matrix.updateRow (evalMat A n) i (fun j=>evaluate (b j) n):=by
  ext k j;by_cases H:k = i <;> simp [evalMat,pUpdateRow,Matrix.updateRow,H]
def pCramer (A:Fin 4→Fin 4→ZP)(b:Fin 4→ZP)(i:Fin 4):ZP:=pDet4 (pUpdateRow A i b)
theorem eval_pCramer (A:Fin 4→Fin 4→ZP)(b:Fin 4→ZP)(i:Fin 4)(n:ℝ):
    evaluate (pCramer A b i) n=Matrix.cramer (evalMat A n)ᵀ (fun j=>evaluate (b j) n) i:=by
  rw [pCramer,eval_pDet4,eval_pUpdateRow,Matrix.cramer_apply,Matrix.updateCol_transpose,Matrix.det_transpose]
#print axioms eval_pDet4
#print axioms eval_pCramer
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly
