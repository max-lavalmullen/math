import MathProofs.CorrelationGapBlockPolynomialGridCert
import MathProofs.CorrelationGapBlockExtendedCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly
noncomputable section
set_option maxHeartbeats 1500000
def extendedBasicChecks (p:PCoeff)(L j:ZP)(ℓ r:ℤ):List ZP:=
  [p.e,p.c,sub (mul p.e L) (add (scale 2 p.c) p.d),
   pR p (const 0) (const 0) (dec j ℓ),
   pR p (const 0) (const 0) (inc j r),
   sub (pR p (const 0) (const 0) (dec (dec j ℓ) 1)) (pR p (const 0) (const 0) (dec j ℓ)),
   sub (pR p (const 0) (const 0) (inc (inc j r) 1)) (pR p (const 0) (const 0) (inc j r)),
   pR p (const 0) (const 0) L,add p.b (mul p.d L),
   pR p L L (dec L 1),
   sub (pR p L L (dec L 2)) (pR p L L (dec L 1)),
   pR p (dec L 1) (dec L 1) L,
   pR p (const 0) (const 1) L,pR p (dec L 1) L L]
def extendedBalChecks (p:PCoeff)(L m:ZP)(H:Fin 3→ZP)(v:Fin 3):List ZP:=
  [sub (pBal p v (dec m 3)) (pBal p v (dec m 2)),
   pBalSlope p v (dec m 3),pBal p v (dec m 2),
   sub (pBal p v (inc (H v) 1)) (pBal p v (H v)),
   pBal p v (H v),pBal p v (dec L 1)]
def midP (m:ZP)(o:Fin 3):ZP:=if o=0 then dec m 1 else if o=1 then m else inc m 1
theorem eval_midP (m:ZP)(o:Fin 3)(x:ℝ):
    evaluate (midP m o) x=evaluate m x+(o.val:ℝ)-1:=by
  fin_cases o <;> simp [midP,eval_dec,eval_inc] <;> ring

def extendedPolynomialCheck (p:PCoeff)(L m j:ZP)(ℓ r:ℤ)(H:Fin 3→ZP)
    (skip:Fin 3→Fin 3→Bool):Prop:=
  (extendedBasicChecks p L j ℓ r).all nonneg=true ∧
  positive (sub p.d (scale 2 p.c))=true ∧
  (∀v:Fin 3,(extendedBalChecks p L m H v).all nonneg=true) ∧
  (∀v o:Fin 3,skip v o=false→nonneg (pBal p v (midP m o))=true)
instance (p:PCoeff)(L m j:ZP)(ℓ r:ℤ)(H:Fin 3→ZP)(skip:Fin 3→Fin 3→Bool):
    Decidable (extendedPolynomialCheck p L m j ℓ r H skip):=by
  unfold extendedPolynomialCheck
  infer_instance
theorem extendedCert_of_poly {p:PCoeff}{LP mP jP:ZP}{L m j:ℕ}{F:Triple→Prop}
    (n:ℝ)(hn:0 ≤ n)
    (eL:evaluate LP n=L)(em:evaluate mP n=m)(ej:evaluate jP n=j)
    {ℓ r:ℕ}{H:Fin 3→ZP}{hi:Fin 3→ℕ}{skip:Fin 3→Fin 3→Bool}
    (eh:∀v,evaluate (H v) n=hi v)
    (hm:3 ≤ m)(hL:m+2 ≤ L)(hj:ℓ+1≤j∧j+r≤L)(hℓ:1≤ℓ)(hr:1≤r)
    (fa:∀q,j-ℓ<q→q<j+r→F (0,0,q))(ff:F (L,L,L))
    (hHigh:∀v,m+1≤hi v∧hi v≤m+2)
    (skipMid:∀v o:Fin 3,skip v o=true→F (balancedTriple v (m-1+o.val)))
    (HC:extendedPolynomialCheck p LP mP jP ℓ r H skip):
    ExtendedCert L m j ℓ r hi (evalCoeff p n) F:=by
  let z:=evalCoeff p n
  have B (x:ZP)(hx:x∈extendedBasicChecks p LP jP ℓ r):0≤evaluate x n:=
    evaluate_nonneg x n hn (List.all_eq_true.mp HC.1 x hx)
  have C (v:Fin 3)(x:ZP)(hx:x∈extendedBalChecks p LP mP H v):0≤evaluate x n:=
    evaluate_nonneg x n hn (List.all_eq_true.mp (HC.2.2.1 v) x hx)
  refine ⟨hm,hL,hj,hℓ,hr,fa,ff,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact B p.e (by simp [extendedBasicChecks])
  · exact B p.c (by simp [extendedBasicChecks])
  · have E:=evaluate_positive _ n hn HC.2.1
    simp [eval_sub,eval_scale,evalCoeff] at E ⊢
    linarith
  · have E:=B (sub (mul p.e LP) (add (scale 2 p.c) p.d)) (by simp [extendedBasicChecks])
    simp [eval_sub,eval_add,eval_mul,eval_scale,eL,evalCoeff] at E ⊢
    linarith
  · have E:=B (pR p (const 0) (const 0) (dec jP ℓ)) (by simp [extendedBasicChecks])
    simpa [eval_pR,eval_const,eval_dec,ej] using E
  · have E:=B (pR p (const 0) (const 0) (inc jP r)) (by simp [extendedBasicChecks])
    simpa [eval_pR,eval_const,eval_inc,ej] using E
  · have E:=B (sub (pR p (const 0) (const 0) (dec (dec jP ℓ) 1)) (pR p (const 0) (const 0) (dec jP ℓ))) (by simp [extendedBasicChecks])
    simp [eval_sub,eval_pR,eval_const,eval_dec,ej] at E
    linarith only [E]
  · have E:=B (sub (pR p (const 0) (const 0) (inc (inc jP r) 1)) (pR p (const 0) (const 0) (inc jP r))) (by simp [extendedBasicChecks])
    simp [eval_sub,eval_pR,eval_const,eval_inc,ej] at E
    linarith only [E]
  · have E:=B (pR p (const 0) (const 0) LP) (by simp [extendedBasicChecks])
    simpa [eval_pR,eval_const,eL] using E
  · have E:=B (add p.b (mul p.d LP)) (by simp [extendedBasicChecks])
    simpa [eval_add,eval_mul,eL,evalCoeff] using E
  · have E:=B (pR p LP LP (dec LP 1)) (by simp [extendedBasicChecks])
    simpa [eval_pR,eval_dec,eL] using E
  · have E:=B (sub (pR p LP LP (dec LP 2)) (pR p LP LP (dec LP 1))) (by simp [extendedBasicChecks])
    simp [eval_sub,eval_pR,eval_dec,eL] at E
    linarith only [E]
  · have E:=B (pR p (const 0) (const 0) LP) (by simp [extendedBasicChecks])
    simpa [eval_pR,eval_const,eL] using E
  · have E:=B (pR p (dec LP 1) (dec LP 1) LP) (by simp [extendedBasicChecks])
    simpa [eval_pR,eval_dec,eL] using E
  · have E:=B (pR p (const 0) (const 1) LP) (by simp [extendedBasicChecks])
    simpa [eval_pR,eval_const,eL] using E
  · have E:=B (pR p (dec LP 1) LP LP) (by simp [extendedBasicChecks])
    simpa [eval_pR,eval_dec,eL] using E
  · intro v
    have E:=C v (sub (pBal p v (dec mP 3)) (pBal p v (dec mP 2))) (by simp [extendedBalChecks])
    simp [eval_sub,eval_pBal,eval_dec,em] at E
    have D:=cubic_step (balA z v) (balB z v) (balC z v) z.e ((m:ℝ)-3)
    have U:((m:ℝ)-3)+1=(m:ℝ)-2:=by ring
    rw [U] at D
    unfold z at D
    unfold balPoly at E
    linarith only [D,E]
  · intro v
    have E:=C v (pBalSlope p v (dec mP 3)) (by simp [extendedBalChecks])
    simpa [eval_pBalSlope,eval_dec,em] using E
  · intro v
    have E:=C v (pBal p v (dec mP 2)) (by simp [extendedBalChecks])
    simpa [eval_pBal,eval_dec,em] using E
  · intro v
    exact (hHigh v).1
  · intro v q Q T N
    have B:q=m-1+(q-(m-1)):=by omega
    let o:Fin 3:=⟨q-(m-1),by have A:hi v≤m+2:=(hHigh v).2;omega⟩
    have O:q=m-1+o.val:=B
    have K:skip v o=false:=by
      cases h:skip v o
      · rfl
      · exact False.elim (N (O.symm ▸ skipMid v o h))
    have E:=evaluate_nonneg _ n hn (HC.2.2.2 v o K)
    rw [eval_pBal,eval_midP,em] at E
    have M:(q:ℝ)=(m:ℝ)+(o.val:ℝ)-1:=by
      rw [O,Nat.cast_add,Nat.cast_sub (by omega:1≤m)]
      ring
    rwa [←M] at E
  · intro v
    have E:=C v (sub (pBal p v (inc (H v) 1)) (pBal p v (H v))) (by simp [extendedBalChecks])
    simp [eval_sub,eval_pBal,eval_inc,eh] at E
    have D:=cubic_step (balA z v) (balB z v) (balC z v) z.e (hi v)
    unfold z at D
    unfold balPoly at E
    linarith only [D,E]
  · intro v
    have E:=C v (pBal p v (H v)) (by simp [extendedBalChecks])
    simpa [eval_pBal,eh] using E
  · intro v
    have E:=C v (pBal p v (dec LP 1)) (by simp [extendedBalChecks])
    simpa [eval_pBal,eval_dec,eL] using E
#print axioms extendedCert_of_poly
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly
