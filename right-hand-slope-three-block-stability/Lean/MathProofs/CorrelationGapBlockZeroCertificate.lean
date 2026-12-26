import MathProofs.CorrelationGapBlockGridCertificate
import MathProofs.CorrelationGapBlockZeroReduction
import MathProofs.CorrelationGapBlockZeroUnivariate
namespace MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 400000
structure GridStrict (L m j r:ℕ)(z:Coeff):Prop where
  cert : GridCert L m j z
  rem : r < 3
  active_ge : m - 1 ≤ j
  activeleft : 0 < z.R 0 0 ((j:ℝ)-1)
  activeright : 0 < z.R 0 0 ((j:ℝ)+1)
  mixedvalue : 0 < z.R 0 L 0
  fullslope : z.b + 2*z.d*L - z.e*(L:ℝ)^2 + 2*z.c*L < 0
  low : ∀v:Fin 3,delta (balB z v) (balC z v) z.e ((m:ℝ)-2) < 0
  center3 : ∀v:Fin 3,0 < balPoly z v ((m:ℝ)+1)
  center1_zero : ∀v:Fin 3,balPoly z v ((m:ℝ)-1) = 0 → r = 0 ∧ v.val = 2
  center2_zero : ∀v:Fin 3,balPoly z v m = 0 → v.val = r ∨ v.val + 1 = r
  endpoint_zero : ∀v:Fin 3,balPoly z v (balEnd L v) = 0 → v.val = 0
  gap : 0 < 2*z.c - z.d + z.e*((m:ℝ)-1)
def Contact (L m j r i k l:ℕ):Prop :=
  (i = 0 ∧ k = 0 ∧ l = j) ∨ (i = L ∧ k = L ∧ l = L) ∨ (r = 0 ∧ ((i = m - 1 ∧ k = m ∧ l = m) ∨ (i = m ∧ k = m ∧ l = m))) ∨ (r = 1 ∧ ((i = m ∧ k = m ∧ l = m) ∨ (i = m ∧ k = m ∧ l = m + 1))) ∨ (r = 2 ∧ ((i = m ∧ k = m ∧ l = m + 1) ∨ (i = m ∧ k = m + 1 ∧ l = m + 1)))
theorem strict_active {L m j r:ℕ}{z:Coeff}(H:GridStrict L m j r z)(q:ℕ)(hq:q ≠ j):
    0 < z.R 0 0 q:=by
  have E:∀x:ℝ,z.R 0 0 x = z.a + z.b*x + z.c*x^2:=by intro x;unfold Coeff.R poly;ring
  have Z:=H.cert.activezero;rw [E] at Z
  have H1:=H.activeleft;rw [E] at H1
  have H2:=H.activeright;rw [E] at H2
  have A:=quadratic_neighbors_strict H.cert.cnonneg Z H1 H2 ((q:ℤ)-(j:ℤ)) (by omega)
  push_cast at A
  have U:(j:ℝ)+((q:ℝ)-(j:ℝ)) = q:=by ring
  rw [U,←E] at A
  exact A
theorem strict_mixed {L m j r:ℕ}{z:Coeff}(H:GridStrict L m j r z)(q:ℕ):0 < z.R 0 L q:=by
  have D:z.R 0 L q - z.R 0 L 0 = (z.b + z.d*L)*q + z.c*(q:ℝ)^2:=by unfold Coeff.R poly;ring
  have H3:=mul_nonneg H.cert.mixedslope (Nat.cast_nonneg q)
  have H4:=mul_nonneg H.cert.cnonneg (sq_nonneg (q:ℝ))
  linarith only [D,H3,H4,H.mixedvalue]
theorem strict_full {L m j r:ℕ}{z:Coeff}(H:GridStrict L m j r z)(q:ℕ)(hq:q < L):0 < z.R L L q:=by
  have D:z.R L L q - z.R L L L = ((q:ℝ)-L)*(z.b + 2*z.d*L - z.e*(L:ℝ)^2 + 2*z.c*L)+z.c*((q:ℝ)-L)^2:=by unfold Coeff.R poly;ring
  have Hq:(q:ℝ) < L:=by exact_mod_cast hq
  have H3:=mul_pos_of_neg_of_neg (sub_neg.mpr Hq) H.fullslope
  have H4:=mul_nonneg H.cert.cnonneg (sq_nonneg ((q:ℝ)-L))
  linarith only [D,H3,H4,H.cert.fullzero]
theorem strict_face {L m j r:ℕ}{z:Coeff}(H:GridStrict L m j r z)(i k:ℕ)
    (hik:i ≤ k)(hk:k ≤ i + 1)(hL:k ≤ L)(hi:i < L):0 < z.R i k L:=by
  have E:k = i ∨ k = i + 1:=by omega
  rcases E with hkEq|hkEq
  · subst k
    let A:=z.R 0 0 L
    let B:=2*z.b + 2*z.d*L
    let C:=2*z.c + z.d - z.e*L
    have F:∀q:ℝ,z.R q q L = A + B*q + C*q^2:=by intro q;unfold A B C Coeff.R poly;ring
    have Z:=H.cert.fullzero;rw [F] at Z
    rw [F]
    exact concave_quadratic_strict_left (hi:=(L:ℝ)) H.cert.faceconcave (Nat.cast_nonneg i) (by exact_mod_cast hi) (strict_active H L (by have T:=H.cert.hj;omega)) (by rw [Z])
  · subst k
    let A:=z.R 0 1 L
    let B:=2*z.b + 2*z.c + z.d*(1 + 2*L)-z.e*L
    let C:=2*z.c + z.d - z.e*L
    have F:∀q:ℝ,z.R q (q + 1) L = A + B*q + C*q^2:=by intro q;unfold A B C Coeff.R poly;ring
    have Lp:1 ≤ L:=by omega
    have X:0 < A:=by
      unfold A Coeff.R
      rw [poly_swap23]
      simpa [Coeff.R] using strict_mixed H 1
    have Y:0 < z.R ((L:ℝ)-1) L L:=by
      have V:=strict_full H (L - 1) (by omega)
      unfold Coeff.R at *
      rw [poly_swap12,poly_swap23]
      simpa [Nat.cast_sub Lp] using V
    have I:((L:ℝ)-1)+1 = L:=by ring
    have Y':0 < A + B*((L:ℝ)-1)+C*((L:ℝ)-1)^2:=by rw [←F,I];exact Y
    push_cast
    rw [F]
    have K:(i:ℝ) ≤ (L:ℝ)-1:=by
      have V:(i:ℝ)+1 ≤ L:=by exact_mod_cast hL
      linarith
    exact concave_quadratic_strict H.cert.faceconcave (Nat.cast_nonneg i) K X Y'
theorem balanced_zero_index {L m j r:ℕ}{z:Coeff}(H:GridStrict L m j r z)(v:Fin 3)(q:ℕ)
    (hq:q ≤ balEnd L v)(Z:balPoly z v q = 0):
    (q = m - 1 ∧ r = 0 ∧ v.val = 2) ∨ (q = m ∧ (v.val = r ∨ v.val + 1 = r)) ∨ (q = L ∧ v.val = 0):=by
  by_cases Q:q = m - 1
  · left;refine ⟨Q,?_⟩
    rw [Q,Nat.cast_sub (show 1 ≤ m from by have T:=H.cert.hm;omega)] at Z
    exact H.center1_zero v (by simpa using Z)
  · by_cases T:q = m
    · right;left;refine ⟨T,?_⟩
      rw [T] at Z
      exact H.center2_zero v Z
    · right;right
      by_cases E:q = balEnd L v
      · rw [E] at Z
        have V:=H.endpoint_zero v Z
        exact ⟨by simpa [balEnd,V] using E,V⟩
      · have P:=cubic_grid_strict_away H.cert.hm (show m + 1 ≤ balEnd L v from by have M:=H.cert.hL;fin_cases v <;> simp [balEnd] <;> omega)
          (le_of_lt H.cert.epos) (H.low v) (H.cert.lowSlope v) (H.cert.high v) (H.cert.center1 v) (H.center3 v) (H.cert.endpoint v) q hq Q T E
        unfold balPoly at Z
        linarith only [P,Z]
theorem balanced_zero_contact {L m j r:ℕ}{z:Coeff}(H:GridStrict L m j r z)(i k l:ℕ)
    (ik:i ≤ k)(kl:k ≤ l)(li:l ≤ i + 1)(hL:l ≤ L)(Z:z.R i k l = 0):Contact L m j r i k l:=by
  have E:(k = i ∧ l = i) ∨ (k = i ∧ l = i + 1) ∨ (k = i + 1 ∧ l = i + 1):=by omega
  rcases E with ⟨Hk,Hl⟩|⟨Hk,Hl⟩|⟨Hk,Hl⟩
  · subst k;subst l
    rw [←balPoly_zero] at Z
    have Q:=balanced_zero_index H 0 i (by simpa [balEnd] using hL) Z
    rcases Q with ⟨A,B,C⟩|⟨A,B|B⟩|⟨A,B⟩
    · norm_num at C
    · have R:r=0:=by simpa using B.symm
      subst r;subst i
      simp [Contact]
    · have R:r=1:=by simpa using B.symm
      subst r;subst i
      simp [Contact]
    · subst i;simp [Contact]
  · subst k;subst l
    push_cast at Z
    rw [←balPoly_one] at Z
    have Q:=balanced_zero_index H 1 i (by simp [balEnd];omega) Z
    rcases Q with ⟨A,B,C⟩|⟨A,B|B⟩|⟨A,B⟩
    · norm_num at C
    · have R:r=1:=by simpa using B.symm
      subst r;subst i
      simp [Contact]
    · have R:r=2:=by simpa using B.symm
      subst r;subst i
      simp [Contact]
    · norm_num at B
  · subst k;subst l
    push_cast at Z
    rw [←balPoly_two] at Z
    have Q:=balanced_zero_index H 2 i (by simp [balEnd];omega) Z
    rcases Q with ⟨A,B,C⟩|⟨A,B|B⟩|⟨A,B⟩
    · have R:i+1=m:=by have M:=H.cert.hm;omega
      unfold Contact
      exact Or.inr (Or.inr (Or.inl ⟨B,Or.inl ⟨A,R,R⟩⟩))
    · have R:r=2:=by simpa using B.symm
      subst r;subst i
      simp [Contact]
    · have R:r=3:=by simpa using B.symm
      have T:=H.rem;omega
    · norm_num at B
theorem reduced_zero_contact {L m j r:ℕ}{z:Coeff}(H:GridStrict L m j r z)
    (i k l:ℕ)(ik:i ≤ k)(kl:k ≤ l)(Z:ZeroAt L z.a z.b z.c z.d z.e i k l)
    (R:SortedReduced L i k l):Contact L m j r i k l:=by
  rcases Z with ⟨I,K,L',Z⟩
  change z.R i k l = 0 at Z
  rcases R with ⟨A,B|B⟩|⟨A,B|B⟩|R
  · subst i;subst k
    have J:l = j:=by by_contra hn;exact (ne_of_gt (strict_active H l hn)) (by simpa using Z)
    exact Or.inl ⟨rfl,rfl,J⟩
  · subst i;subst l
    have E:=strict_mixed H k
    unfold Coeff.R at *
    rw [poly_swap23] at E
    exfalso;exact (ne_of_gt E) (by simpa using Z)
  · subst k;subst l
    have J:i = L:=by
      by_contra N
      have E:=strict_full H i (by omega)
      unfold Coeff.R at *
      rw [poly_swap12,poly_swap23] at Z
      -- symmetry rearranges the first coordinate to the last.
      linarith only [E,Z]
    exact Or.inr (Or.inl ⟨J,rfl,rfl⟩)
  · subst l
    by_cases J:i = L
    · have K':k = L:=by omega
      exact Or.inr (Or.inl ⟨J,K',rfl⟩)
    · have E:=strict_face H i k ik B K (by omega)
      linarith only [Z,E]
  · exact balanced_zero_contact H i k l ik kl R L' Z
theorem all_zero_contact {L m j r:ℕ}{z:Coeff}(H:GridStrict L m j r z)
    (i k l:ℕ)(ik:i ≤ k)(kl:k ≤ l)(Z:ZeroAt L z.a z.b z.c z.d z.e i k l):
    Contact L m j r i k l:=by
  let G:ℕ → Prop:=fun t=>t = 0 ∨ m - 1 ≤ t
  have C:∀i k l,i ≤ k → k ≤ l → ZeroAt L z.a z.b z.c z.d z.e i k l → SortedReduced L i k l → G i ∧ G k ∧ G l:=by
    intro i k l I K Z R
    have X:=reduced_zero_contact H i k l I K Z R
    have A:=H.active_ge
    have B:=H.cert.hL
    unfold G Contact at *
    omega
  have D:∀t:ℕ,G t → 2*z.c - z.d + z.e*t ≠ 0:=by
    intro t ht
    rcases ht with rfl|ht
    · simp
      exact ne_of_lt H.cert.spreadneg
    · have X:(m:ℝ)-1 ≤ t:=by
        have M:(m - 1:ℕ) ≤ t:=ht
        rw [←Nat.cast_one,←Nat.cast_sub (show 1 ≤ m from by have T:=H.cert.hm;omega)]
        exact_mod_cast M
      have Y:=mul_nonneg (le_of_lt H.cert.epos) (sub_nonneg.mpr X)
      have V:0 < 2*z.c - z.d + z.e*t:=by linarith only [Y,H.gap]
      exact ne_of_gt V
  have B:0 < 2*z.c - z.d + z.e*L:=by
    have K:(m:ℝ)-1 ≤ L:=by
      have M:(m:ℝ)+2 ≤ L:=by exact_mod_cast H.cert.hL
      linarith
    have P:=mul_nonneg (le_of_lt H.cert.epos) (sub_nonneg.mpr K)
    linarith only [H.gap,P]
  have R:=all_zero_sorted_reduced (cert_grid H.cert) H.cert.spreadneg B G C D Z ik kl
  exact reduced_zero_contact H i k l ik kl Z R
#print axioms all_zero_contact
end
end MathProofs.CorrelationGapBlockGridReduction
