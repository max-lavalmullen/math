import MathProofs.CorrelationGapBlockExcludedCertificate
import MathProofs.CorrelationGapBlockCertificatePolynomial
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly
noncomputable section
set_option maxHeartbeats 1500000

structure PCoeff where
  a:ZP
  b:ZP
  c:ZP
  d:ZP
  e:ZP
def evalCoeff (p:PCoeff)(n:ℝ):Coeff:=⟨evaluate p.a n,evaluate p.b n,evaluate p.c n,evaluate p.d n,evaluate p.e n⟩
def pR (p:PCoeff)(i j k:ZP):ZP:=
  sub (add (add (add p.a (mul p.b (add (add i j) k))) (mul p.c (add (add (sq i) (sq j)) (sq k))))
       (mul p.d (add (add (mul i j) (mul j k)) (mul k i)))) (mul p.e (mul (mul i j) k))
theorem eval_pR (p:PCoeff)(i j k:ZP)(n:ℝ):
    evaluate (pR p i j k) n = (evalCoeff p n).R (evaluate i n) (evaluate j n) (evaluate k n):=by
  simp [pR,evalCoeff,Coeff.R,poly,eval_add,eval_sub,eval_mul,eval_sq];ring
def pBal (p:PCoeff)(v:Fin 3)(q:ZP):ZP:=
  if v = 0 then pR p q q q else if v = 1 then pR p q q (add q (const 1)) else pR p q (add q (const 1)) (add q (const 1))
theorem eval_pBal (p:PCoeff)(v:Fin 3)(q:ZP)(n:ℝ):
    evaluate (pBal p v q) n = balPoly (evalCoeff p n) v (evaluate q n):=by
  fin_cases v <;> simp [pBal,eval_pR,eval_add,eval_const,balPoly_zero,balPoly_one,balPoly_two]
def pBalSlope (p:PCoeff)(v:Fin 3)(q:ZP):ZP:=
  sub (sub (scale 2 (sub (add (scale 3 p.c) (scale 3 p.d)) (scale (v.val:ℤ) p.e))) (scale 3 p.e)) (scale 6 (mul p.e q))
theorem eval_pBalSlope (p:PCoeff)(v:Fin 3)(q:ZP)(n:ℝ):
    evaluate (pBalSlope p v q) n = deltaSlope (balC (evalCoeff p n) v) (evalCoeff p n).e (evaluate q n):=by
  simp [pBalSlope,eval_sub,eval_add,eval_scale,eval_mul,deltaSlope,balC,evalCoeff];ring
def dec (q:ZP)(a:ℤ):ZP:=sub q (const a)
def inc (q:ZP)(a:ℤ):ZP:=add q (const a)
theorem eval_dec (q:ZP)(a:ℤ)(n:ℝ):evaluate (dec q a) n = evaluate q n - a:=by simp [dec,eval_sub,eval_const]
theorem eval_inc (q:ZP)(a:ℤ)(n:ℝ):evaluate (inc q a) n = evaluate q n + a:=by simp [inc,eval_add,eval_const]

-- The booleans are exact coefficient checks on explicit integer polynomials.
def basicChecks (p:PCoeff)(L j:ZP):List ZP:=
  [p.e,p.c,sub (mul p.e L) (add (scale 2 p.c) p.d),
   pR p (const 0) (const 0) (dec j 1),
   pR p (const 0) (const 0) (inc j 1),
   sub (pR p (const 0) (const 0) (dec j 2)) (pR p (const 0) (const 0) (dec j 1)),
   sub (pR p (const 0) (const 0) (inc j 2)) (pR p (const 0) (const 0) (inc j 1)),
   pR p (const 0) (const 0) L,add p.b (mul p.d L),
   pR p L L (dec L 1),
   sub (pR p L L (dec L 2)) (pR p L L (dec L 1)),
   pR p (dec L 1) (dec L 1) L,
   pR p (const 0) (const 1) L,pR p (dec L 1) L L]
def balChecks (p:PCoeff)(L m:ZP)(v:Fin 3):List ZP:=
  [sub (pBal p v (dec m 3)) (pBal p v (dec m 2)),
   pBalSlope p v (dec m 3),pBal p v (dec m 2),
   sub (pBal p v (inc m 2)) (pBal p v (inc m 1)),
   pBal p v (inc m 1),pBal p v (dec L 1)]
structure PolynomialGridCheck (p:PCoeff)(L m j:ZP)(r:ℕ):Prop where
  basic : (basicChecks p L j).all nonneg = true
  spread : positive (sub p.d (scale 2 p.c))=true
  balanced : ∀v:Fin 3,(balChecks p L m v).all nonneg = true
  center1 : ∀v:Fin 3,¬(r = 0∧v.val = 2)→nonneg (pBal p v (dec m 1))=true
  center2 : ∀v:Fin 3,¬(v.val = r∨v.val + 1 = r)→nonneg (pBal p v m)=true
-- A decidable representation of this certificate, with no classical decision procedure.
def polynomialCheck (p:PCoeff)(L m j:ZP)(r:ℕ):Prop:=
  (basicChecks p L j).all nonneg = true ∧
  positive (sub p.d (scale 2 p.c))=true ∧
  (∀v:Fin 3,(balChecks p L m v).all nonneg = true) ∧
  (∀v:Fin 3,¬(r = 0∧v.val = 2)→nonneg (pBal p v (dec m 1))=true) ∧
  (∀v:Fin 3,¬(v.val = r∨v.val + 1 = r)→nonneg (pBal p v m)=true)
instance (p:PCoeff)(L m j:ZP)(r:ℕ):Decidable (polynomialCheck p L m j r):=by unfold polynomialCheck;infer_instance
theorem check_to_structure {p:PCoeff}{L m j:ZP}{r:ℕ}(H:polynomialCheck p L m j r):PolynomialGridCheck p L m j r:=
  ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1,H.2.2.2.2⟩

theorem eval_basic {p:PCoeff}{LP jP:ZP}{n:ℝ}(hn:0 ≤ n)
    (H:(basicChecks p LP jP).all nonneg = true)
    (x:ZP)(hx:x∈basicChecks p LP jP):0 ≤ evaluate x n:=
  evaluate_nonneg x n hn (List.all_eq_true.mp H x hx)
theorem eval_bal {p:PCoeff}{LP mP:ZP}{n:ℝ}(hn:0 ≤ n)
    (H:∀v:Fin 3,(balChecks p LP mP v).all nonneg = true)
    (v:Fin 3)(x:ZP)(hx:x∈balChecks p LP mP v):0 ≤ evaluate x n:=
  evaluate_nonneg x n hn (List.all_eq_true.mp (H v) x hx)
theorem pBalStep_eq (p:PCoeff)(v:Fin 3)(q:ZP)(n:ℝ):
    evaluate (sub (pBal p v (inc q 1)) (pBal p v q)) n=
      delta (balB (evalCoeff p n) v) (balC (evalCoeff p n) v) (evalCoeff p n).e (evaluate q n):=by
  rw [eval_sub,eval_pBal,eval_pBal,eval_inc]
  simp only [Int.cast_one,balPoly,cubic_step]
#print axioms eval_pR
#print axioms eval_pBal
#print axioms check_to_structure
theorem excludedCert_of_poly {p:PCoeff}{LP mP jP:ZP}{r L m j:ℕ}{F:Triple→Prop}
    (n:ℝ)(hn:0 ≤ n)
    (eL:evaluate LP n=L)(em:evaluate mP n=m)(ej:evaluate jP n=j)
    (hm:3 ≤ m)(hL:m+2 ≤ L)(hj:2 ≤ j∧j+2 ≤ L)
    (fa:F (0,0,j))(ff:F (L,L,L))
    (skip1:∀v:Fin 3,r=0∧v.val=2→F (balancedTriple v (m-1)))
    (skip2:∀v:Fin 3,(v.val=r∨v.val+1=r)→F (balancedTriple v m))
    (H:PolynomialGridCheck p LP mP jP r):
    ExcludedCert L m j (evalCoeff p n) F:=by
  let z:=evalCoeff p n
  have B:=eval_basic hn H.basic
  have C:=eval_bal hn H.balanced
  refine ⟨hm,hL,hj,fa,ff,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact B p.e (by simp [basicChecks])
  · exact B p.c (by simp [basicChecks])
  · have E:=evaluate_positive _ n hn H.spread
    simp [eval_sub,eval_scale,evalCoeff] at E ⊢
    linarith
  · have E:=B (sub (mul p.e LP) (add (scale 2 p.c) p.d)) (by simp [basicChecks])
    simp [eval_sub,eval_add,eval_mul,eval_scale,eL,evalCoeff] at E ⊢
    linarith
  · have E:=B (pR p (const 0) (const 0) (dec jP 1)) (by simp [basicChecks])
    simpa [eval_pR,eval_const,eval_dec,ej] using E
  · have E:=B (pR p (const 0) (const 0) (inc jP 1)) (by simp [basicChecks])
    simpa [eval_pR,eval_const,eval_inc,ej] using E
  · have E:=B (sub (pR p (const 0) (const 0) (dec jP 2)) (pR p (const 0) (const 0) (dec jP 1))) (by simp [basicChecks])
    simp [eval_sub,eval_pR,eval_const,eval_dec,ej] at E
    linarith only [E]
  · have E:=B (sub (pR p (const 0) (const 0) (inc jP 2)) (pR p (const 0) (const 0) (inc jP 1))) (by simp [basicChecks])
    simp [eval_sub,eval_pR,eval_const,eval_inc,ej] at E
    linarith only [E]
  · have E:=B (pR p (const 0) (const 0) LP) (by simp [basicChecks])
    simpa [eval_pR,eval_const,eL] using E
  · have E:=B (add p.b (mul p.d LP)) (by simp [basicChecks])
    simpa [eval_add,eval_mul,eL,evalCoeff] using E
  · have E:=B (pR p LP LP (dec LP 1)) (by simp [basicChecks])
    simpa [eval_pR,eval_dec,eL] using E
  · have E:=B (sub (pR p LP LP (dec LP 2)) (pR p LP LP (dec LP 1))) (by simp [basicChecks])
    simp [eval_sub,eval_pR,eval_dec,eL] at E
    linarith only [E]
  · have E:=B (pR p (const 0) (const 0) LP) (by simp [basicChecks])
    simpa [eval_pR,eval_const,eL] using E
  · have E:=B (pR p (dec LP 1) (dec LP 1) LP) (by simp [basicChecks])
    simpa [eval_pR,eval_dec,eL] using E
  · have E:=B (pR p (const 0) (const 1) LP) (by simp [basicChecks])
    simpa [eval_pR,eval_const,eL] using E
  · have E:=B (pR p (dec LP 1) LP LP) (by simp [basicChecks])
    simpa [eval_pR,eval_dec,eL] using E
  · intro v
    have E:=C v (sub (pBal p v (dec mP 3)) (pBal p v (dec mP 2))) (by simp [balChecks])
    simp [eval_sub,eval_pBal,eval_dec,em] at E
    have D:=cubic_step (balA z v) (balB z v) (balC z v) z.e ((m:ℝ)-3)
    have U:((m:ℝ)-3)+1=(m:ℝ)-2:=by ring
    rw [U] at D
    unfold z at D
    unfold balPoly at E
    linarith only [D,E]
  · intro v
    have E:=C v (pBalSlope p v (dec mP 3)) (by simp [balChecks])
    simpa [eval_pBalSlope,eval_dec,em] using E
  · intro v
    have E:=C v (pBal p v (dec mP 2)) (by simp [balChecks])
    simpa [eval_pBal,eval_dec,em] using E
  · intro v q Q N
    rcases Q with Q|Q
    · subst q
      have K:¬(r=0∧v.val=2):=fun h=>N (skip1 v h)
      have E:=evaluate_nonneg _ n hn (H.center1 v K)
      have M:((m-1:ℕ):ℝ)=(m:ℝ)-1:=by rw [Nat.cast_sub (by omega:1 ≤ m)];norm_num
      rw [M]
      simpa [eval_pBal,eval_dec,em] using E
    · subst q
      have K:¬(v.val=r∨v.val+1=r):=fun h=>N (skip2 v h)
      have E:=evaluate_nonneg _ n hn (H.center2 v K)
      simpa [eval_pBal,em] using E
  · intro v
    have E:=C v (sub (pBal p v (inc mP 2)) (pBal p v (inc mP 1))) (by simp [balChecks])
    simp [eval_sub,eval_pBal,eval_inc,em] at E
    have D:=cubic_step (balA z v) (balB z v) (balC z v) z.e ((m:ℝ)+1)
    have U:((m:ℝ)+1)+1=(m:ℝ)+2:=by ring
    rw [U] at D
    unfold z at D
    unfold balPoly at E
    linarith only [D,E]
  · intro v
    have E:=C v (pBal p v (inc mP 1)) (by simp [balChecks])
    simpa [eval_pBal,eval_inc,em] using E
  · intro v
    have E:=C v (pBal p v (dec LP 1)) (by simp [balChecks])
    simpa [eval_pBal,eval_dec,eL] using E
#print axioms excludedCert_of_poly
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly
