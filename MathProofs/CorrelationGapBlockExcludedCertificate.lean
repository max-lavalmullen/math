import MathProofs.CorrelationGapBlockExcludedUnivariate
import MathProofs.CorrelationGapBlockGridCertificate
namespace MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000

def balancedTriple (v:Fin 3)(q:ℕ):Triple:=
  if v = 0 then (q,q,q) else if v = 1 then (q,q,q + 1) else (q,q + 1,q + 1)
structure ExcludedCert (L m j:ℕ)(z:Coeff)(F:Triple→Prop):Prop where
  hm : 3 ≤ m
  hL : m + 2 ≤ L
  hj : 2 ≤ j ∧ j + 2 ≤ L
  forbidden_active : F (0,0,j)
  forbidden_full : F (L,L,L)
  e_nonneg : 0 ≤ z.e
  c_nonneg : 0 ≤ z.c
  spread_neg : 2*z.c - z.d < 0
  face_concave : 2*z.c + z.d - z.e*L ≤ 0
  activeL : 0 ≤ z.R 0 0 ((j:ℝ)-1)
  activeR : 0 ≤ z.R 0 0 ((j:ℝ)+1)
  activeLD : z.R 0 0 ((j:ℝ)-1)≤z.R 0 0 ((j:ℝ)-2)
  activeRD : z.R 0 0 ((j:ℝ)+1)≤z.R 0 0 ((j:ℝ)+2)
  mixed0 : 0 ≤ z.R 0 0 L
  mixedSlope : 0 ≤ z.b + z.d*L
  fullPrev : 0 ≤ z.R L L ((L:ℝ)-1)
  fullDec : z.R L L ((L:ℝ)-1)≤z.R L L ((L:ℝ)-2)
  diagStart : 0 ≤ z.R 0 0 L
  diagEnd : 0 ≤ z.R ((L:ℝ)-1) ((L:ℝ)-1) L
  adjStart : 0 ≤ z.R 0 1 L
  adjEnd : 0 ≤ z.R ((L:ℝ)-1) L L
  balLow : ∀v:Fin 3,delta (balB z v) (balC z v) z.e ((m:ℝ)-3)≤0
  balSlope : ∀v:Fin 3,0 ≤ deltaSlope (balC z v) z.e ((m:ℝ)-3)
  balStart : ∀v:Fin 3,0 ≤ balPoly z v ((m:ℝ)-2)
  balMid : ∀v:Fin 3,∀q:ℕ,(q = m - 1∨q = m)→¬F (balancedTriple v q)→0 ≤ balPoly z v q
  balHigh : ∀v:Fin 3,0 ≤ delta (balB z v) (balC z v) z.e ((m:ℝ)+1)
  balHighStart : ∀v:Fin 3,0 ≤ balPoly z v ((m:ℝ)+1)
  balEnd : ∀v:Fin 3,0 ≤ balPoly z v ((L:ℝ)-1)

theorem excluded_cert_edges {L m j:ℕ}{z:Coeff}{F:Triple→Prop}(H:ExcludedCert L m j z F)(q:ℕ)(hq:q ≤ L):
    (¬F (0,0,q)→0 ≤ z.R 0 0 q)∧
    (¬F (0,q,L)→0 ≤ z.R 0 q L)∧
    (¬F (q,L,L)→0 ≤ z.R q L L):=by
  have E:∀x:ℝ,z.R 0 0 x = quadratic z.a z.b z.c x:=by intro x;unfold Coeff.R poly quadratic;ring
  have AL:=H.activeL;rw [E] at AL
  have AR:=H.activeR;rw [E] at AR
  have LD:=H.activeLD;rw [E,E] at LD
  have RD:=H.activeRD;rw [E,E] at RD
  have LD':qdelta z.b z.c ((j:ℝ)-2)≤0:=by
    have H:=quadratic_step z.a z.b z.c ((j:ℝ)-2)
    have Q:((j:ℝ)-2)+1 = (j:ℝ)-1:=by ring
    rw [Q] at H
    linarith only [H,LD]
  have RD':0 ≤ qdelta z.b z.c ((j:ℝ)+1):=by
    have H:=quadratic_step z.a z.b z.c ((j:ℝ)+1)
    have Q:((j:ℝ)+1)+1 = (j:ℝ)+2:=by ring
    rw [Q] at H
    linarith only [H,RD]
  refine ⟨?_,?_,?_⟩
  · intro N
    have Q:q ≠ j:=by intro h;subst q;exact N H.forbidden_active
    rw [E]
    exact quadratic_gap H.c_nonneg H.hj.1 AL AR LD' RD' q Q
  · intro _
    have E:z.R 0 q L = quadratic (z.R 0 0 L) (z.b + z.d*L) z.c q:=by unfold Coeff.R poly quadratic;ring
    rw [E]
    apply quadratic_right (m:=0) H.c_nonneg
    · unfold qdelta;have A:=H.mixedSlope;have B:=H.c_nonneg;norm_num at *;linarith
    · simpa [quadratic] using H.mixed0
    · omega
  · intro N
    have Q:q < L:=by
      by_contra hn
      have A:q=L:=by omega
      exact N (by simpa [A] using H.forbidden_full)
    let a:=z.R 0 L L
    let b:=z.b + 2*z.d*L - z.e*(L:ℝ)^2
    have E:∀x:ℝ,z.R x L L = quadratic a b z.c x:=by intro x;unfold a b Coeff.R poly quadratic;ring
    -- use symmetry directly to avoid rewriting the two occurrences inconsistently.
    have EQ:∀x:ℝ,z.R L L x = z.R x L L:=by intro x;unfold Coeff.R poly;ring
    have A:=H.fullPrev; rw [EQ,E] at A
    have D:=H.fullDec; rw [EQ,EQ,E,E] at D
    have M:((L - 1:ℕ):ℝ)=(L:ℝ)-1:=by rw [Nat.cast_sub (by have T:=H.hL;omega:1 ≤ L)];norm_num
    have M':((L - 1:ℕ):ℝ)-1 = (L:ℝ)-2:=by rw [M];ring
    have S:qdelta b z.c ((L:ℝ)-2)≤0:=by
      have T:=quadratic_step a b z.c ((L:ℝ)-2)
      have I:((L:ℝ)-2)+1 = (L:ℝ)-1:=by ring
      rw [I] at T;linarith only [T,D]
    rw [E]
    exact quadratic_left (m:=L - 1) H.c_nonneg (by have T:=H.hL;have U:=H.hm;omega) (by rwa [M']) (by rwa [M]) q (by omega)

theorem excluded_cert_face {L m j:ℕ}{z:Coeff}{F:Triple→Prop}(H:ExcludedCert L m j z F)(i k:ℕ)
    (ik:i ≤ k)(ki:k ≤ i + 1)(kL:k ≤ L)(N:¬F (i,k,L)):0 ≤ z.R i k L:=by
  have E:k = i∨k = i + 1:=by omega
  rcases E with E|E
  · subst k
    have Q:i < L:=by
      by_contra hn
      have A:i=L:=by omega
      exact N (by simpa [A] using H.forbidden_full)
    let A:=z.R 0 0 L
    let B:=2*z.b + 2*z.d*L
    let C:=2*z.c + z.d - z.e*L
    have F':∀q:ℝ,z.R q q L = A + B*q + C*q^2:=by intro q;unfold A B C Coeff.R poly;ring
    have V:=H.diagEnd;rw [F'] at V
    rw [F']
    have K:(i:ℝ)≤(L:ℝ)-1:=by
      have T:(i:ℝ)+1 ≤ L:=by exact_mod_cast (show i + 1 ≤ L from by omega)
      linarith
    exact concave_quadratic_minimum H.face_concave (Nat.cast_nonneg i) K H.diagStart V
  · subst k
    let A:=z.R 0 1 L
    let B:=2*z.b + 2*z.c + z.d*(1 + 2*L)-z.e*L
    let C:=2*z.c + z.d - z.e*L
    have F':∀q:ℝ,z.R q (q + 1) L = A + B*q + C*q^2:=by intro q;unfold A B C Coeff.R poly;ring
    have I:((L:ℝ)-1)+1 = L:=by ring
    have V:0 ≤ A + B*((L:ℝ)-1)+C*((L:ℝ)-1)^2:=by rw [←F',I];exact H.adjEnd
    push_cast;rw [F']
    have K:(i:ℝ)≤(L:ℝ)-1:=by
      have T:(i:ℝ)+1 ≤ L:=by exact_mod_cast kL
      linarith
    exact concave_quadratic_minimum H.face_concave (Nat.cast_nonneg i) K H.adjStart V
theorem excluded_balanced_index {L m j:ℕ}{z:Coeff}{F:Triple→Prop}(H:ExcludedCert L m j z F)(v:Fin 3)(q:ℕ)
    (hq:q ≤ L - 1)(N:¬F (balancedTriple v q)):0 ≤ balPoly z v q:=by
  by_cases Q:q ≤ m - 2
  · exact cubic_lower_range H.hm H.e_nonneg (H.balLow v) (H.balSlope v) (H.balStart v) q Q
  · by_cases T:q ≤ m
    · exact H.balMid v q (by omega) N
    · have E:0 ≤ balPoly z v (L - 1:ℕ):=by
        rw [Nat.cast_sub (by have T:=H.hL;omega:1 ≤ L)]
        simpa using H.balEnd v
      exact cubic_upper_range H.e_nonneg (H.balHigh v) (H.balHighStart v) E q (by omega) hq
theorem excluded_cert_balanced {L m j:ℕ}{z:Coeff}{F:Triple→Prop}(H:ExcludedCert L m j z F)(i k l:ℕ)
    (ik:i ≤ k)(kl:k ≤ l)(li:l ≤ i + 1)(hL:l ≤ L)(N:¬F (i,k,l)):0 ≤ z.R i k l:=by
  have E:(k = i∧l = i)∨(k = i∧l = i + 1)∨(k = i + 1∧l = i + 1):=by omega
  rcases E with ⟨A,B⟩|⟨A,B⟩|⟨A,B⟩
  · subst k;subst l
    have Q:i ≤ L-1:=by
      by_contra hn
      have E:i=L:=by omega
      exact N (by simpa [E] using H.forbidden_full)
    rw [←balPoly_zero]
    exact excluded_balanced_index H 0 i Q (by simpa [balancedTriple] using N)
  · subst k;subst l
    push_cast;rw [←balPoly_one]
    exact excluded_balanced_index H 1 i (by omega) (by simpa [balancedTriple] using N)
  · subst k;subst l
    push_cast;rw [←balPoly_two]
    exact excluded_balanced_index H 2 i (by omega) (by simpa [balancedTriple] using N)
theorem excluded_cert_grid {L m j:ℕ}{z:Coeff}{F:Triple→Prop}(H:ExcludedCert L m j z F)
    (S:SymForbidden F)(neighbors:∀i k l:ℕ,i ≤ k→k ≤ l→l ≤ L→¬F (i,k,l)→nearForbidden L F (i,k,l)→0 ≤ z.R i k l)
    (i k l:ℕ)(I:i ≤ L)(K:k ≤ L)(B:l ≤ L)(N:¬F (i,k,l)):0 ≤ z.R i k l:=by
  exact grid_reduction_excluding S H.spread_neg (excluded_cert_edges H) (excluded_cert_face H)
    (excluded_cert_balanced H) neighbors (i,k,l) (mem_grid.mpr ⟨I,K,B⟩) N
#print axioms excluded_cert_grid
end
end MathProofs.CorrelationGapBlockGridReduction
