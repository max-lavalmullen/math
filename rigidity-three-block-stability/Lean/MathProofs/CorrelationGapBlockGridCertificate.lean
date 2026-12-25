import MathProofs.CorrelationGapBlockGridUnivariate
namespace MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000

structure Coeff where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ

def Coeff.R (z:Coeff)(i j k:ℝ):ℝ:=poly z.a z.b z.c z.d z.e i j k
def choose2 (v:Fin 3):ℝ:=if v.val=2 then 1 else 0
def balA (z:Coeff)(v:Fin 3):ℝ:=z.a+z.b*v.val+z.c*v.val+z.d*choose2 v
def balB (z:Coeff)(v:Fin 3):ℝ:=3*z.b+2*v.val*(z.c+z.d)-z.e*choose2 v
def balC (z:Coeff)(v:Fin 3):ℝ:=3*z.c+3*z.d-z.e*v.val
def balEnd (L:ℕ)(v:Fin 3):ℕ:=if v.val=0 then L else L-1
def balPoly (z:Coeff)(v:Fin 3)(q:ℝ):ℝ:=cubic (balA z v) (balB z v) (balC z v) z.e q

theorem balPoly_zero (z:Coeff)(q:ℝ):balPoly z 0 q=z.R q q q:=by
  simp [balPoly,balA,balB,balC,choose2,Coeff.R,poly,cubic];ring
theorem balPoly_one (z:Coeff)(q:ℝ):balPoly z 1 q=z.R q q (q+1):=by
  simp [balPoly,balA,balB,balC,choose2,Coeff.R,poly,cubic];ring
theorem balPoly_two (z:Coeff)(q:ℝ):balPoly z 2 q=z.R q (q+1) (q+1):=by
  simp [balPoly,balA,balB,balC,choose2,Coeff.R,poly,cubic];ring

structure GridCert (L m j:ℕ)(z:Coeff):Prop where
  hm : 2 ≤ m
  hL : m+2 ≤ L
  hj : 0 < j ∧ j < L
  epos : 0 < z.e
  cnonneg : 0 ≤ z.c
  spreadneg : 2*z.c-z.d < 0
  faceconcave : 2*z.c+z.d-z.e*L ≤ 0
  activezero : z.R 0 0 j=0
  activeleft : 0 ≤ z.R 0 0 ((j:ℝ)-1)
  activeright : 0 ≤ z.R 0 0 ((j:ℝ)+1)
  mixedvalue : 0 ≤ z.R 0 L 0
  mixedslope : 0 ≤ z.b+z.d*L
  fullzero : z.R L L L=0
  fullslope : z.b+2*z.d*L-z.e*(L:ℝ)^2+2*z.c*L ≤ 0
  low : ∀ v:Fin 3,delta (balB z v) (balC z v) z.e ((m:ℝ)-2) ≤ 0
  lowSlope : ∀ v:Fin 3,0 ≤ deltaSlope (balC z v) z.e ((m:ℝ)-2)
  high : ∀ v:Fin 3,0 ≤ delta (balB z v) (balC z v) z.e ((m:ℝ)+1)
  center1 : ∀ v:Fin 3,0 ≤ balPoly z v ((m:ℝ)-1)
  center2 : ∀ v:Fin 3,0 ≤ balPoly z v m
  center3 : ∀ v:Fin 3,0 ≤ balPoly z v ((m:ℝ)+1)
  endpoint : ∀ v:Fin 3,0 ≤ balPoly z v (balEnd L v)

theorem cert_edges {L m j:ℕ}{z:Coeff}(H:GridCert L m j z)(q:ℕ)(hq:q ≤ L):
    0 ≤ z.R 0 0 q ∧ 0 ≤ z.R 0 L q ∧ 0 ≤ z.R L L q:=by
  have E:∀ x:ℝ,z.R 0 0 x=z.a+z.b*x+z.c*x^2:=by intro x;unfold Coeff.R poly;ring
  have Z:=H.activezero;rw [E] at Z
  have H1:=H.activeleft;rw [E] at H1
  have H2:=H.activeright;rw [E] at H2
  have A:=quadratic_from_neighbors H.cnonneg Z H1 H2 ((q:ℤ)-(j:ℤ))
  push_cast at A
  have U:(j:ℝ)+((q:ℝ)-(j:ℝ))=q:=by ring
  rw [U,←E] at A
  refine ⟨A,?_,?_⟩
  · have D:z.R 0 L q-z.R 0 L 0=(z.b+z.d*L)*q+z.c*(q:ℝ)^2:=by unfold Coeff.R poly;ring
    have H3:=mul_nonneg H.mixedslope (Nat.cast_nonneg q)
    have H4:=mul_nonneg H.cnonneg (sq_nonneg (q:ℝ))
    linarith only [D,H3,H4,H.mixedvalue]
  · have D:z.R L L q-z.R L L L =
      ((q:ℝ)-L)*(z.b+2*z.d*L-z.e*(L:ℝ)^2+2*z.c*L)+z.c*((q:ℝ)-L)^2:=by unfold Coeff.R poly;ring
    have Hq:(q:ℝ) ≤ L:=by exact_mod_cast hq
    have H3:=mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr Hq) H.fullslope
    have H4:=mul_nonneg H.cnonneg (sq_nonneg ((q:ℝ)-L))
    linarith only [D,H3,H4,H.fullzero]

theorem cert_face {L m j:ℕ}{z:Coeff}(H:GridCert L m j z)(i k:ℕ)
    (hik:i ≤ k)(hk:k ≤ i+1)(hL:k ≤ L):0 ≤ z.R i k L:=by
  have E:k=i ∨ k=i+1:=by omega
  rcases E with hkEq|hkEq
  · subst k
    let A:=z.R 0 0 L
    let B:=2*z.b+2*z.d*L
    let C:=2*z.c+z.d-z.e*L
    have F:∀ q:ℝ,z.R q q L=A+B*q+C*q^2:=by intro q;unfold A B C Coeff.R poly;ring
    have Z:=H.fullzero;rw [F] at Z
    rw [F]
    exact concave_quadratic_minimum (hi := (L:ℝ)) H.faceconcave (Nat.cast_nonneg i) (by exact_mod_cast hL) (cert_edges H L le_rfl).1 (by rw [Z])
  · subst k
    let A:=z.R 0 1 L
    let B:=2*z.b+2*z.c+z.d*(1+2*L)-z.e*L
    let C:=2*z.c+z.d-z.e*L
    have F:∀ q:ℝ,z.R q (q+1) L=A+B*q+C*q^2:=by intro q;unfold A B C Coeff.R poly;ring
    have Lp:1 ≤ L:=by omega
    have X:0 ≤ A:=by
      unfold A Coeff.R
      rw [poly_swap23]
      simpa [Coeff.R] using (cert_edges H 1 Lp).2.1
    have Y:0 ≤ z.R ((L:ℝ)-1) L L:=by
      have V:= (cert_edges H (L-1) (by omega)).2.2
      unfold Coeff.R at *
      rw [poly_swap12,poly_swap23]
      simpa [Nat.cast_sub Lp] using V
    have I:((L:ℝ)-1)+1=L:=by ring
    have Y':0 ≤ A+B*((L:ℝ)-1)+C*((L:ℝ)-1)^2:=by
      rw [←F,I]
      exact Y
    push_cast
    rw [F]
    have K:(i:ℝ) ≤ (L:ℝ)-1:=by
      have V:(i:ℝ)+1 ≤ L:=by exact_mod_cast hL
      linarith
    exact concave_quadratic_minimum H.faceconcave (Nat.cast_nonneg i) K X Y'

theorem cert_balanced {L m j:ℕ}{z:Coeff}(H:GridCert L m j z)(i k l:ℕ)
    (hik:i ≤ k)(hkl:k ≤ l)(hli:l ≤ i+1)(hL:l ≤ L):0 ≤ z.R i k l:=by
  have V:∀ v:Fin 3,∀ q ≤ balEnd L v,0 ≤ balPoly z v q:=by
    intro v
    apply cubic_grid_minimum H.hm _ (le_of_lt H.epos) (H.low v) (H.lowSlope v) (H.high v) (H.center1 v) (H.center2 v) (H.center3 v) (H.endpoint v)
    have Hm:=H.hL
    fin_cases v <;> simp [balEnd] <;> omega
  have E:(k=i ∧ l=i) ∨ (k=i ∧ l=i+1) ∨ (k=i+1 ∧ l=i+1):=by omega
  rcases E with ⟨Hk,Hl⟩|⟨Hk,Hl⟩|⟨Hk,Hl⟩
  · subst k;subst l
    rw [←balPoly_zero]
    exact V 0 i (by simpa [balEnd] using hL)
  · subst k;subst l
    push_cast
    rw [←balPoly_one]
    exact V 1 i (by simp [balEnd];omega)
  · subst k;subst l
    push_cast
    rw [←balPoly_two]
    exact V 2 i (by simp [balEnd];omega)

theorem cert_grid {L m j:ℕ}{z:Coeff}(H:GridCert L m j z):
    ∀ i k l:ℕ,i ≤ L→k ≤ L→l ≤ L→0 ≤ z.R i k l:=by
  intro i k l hi hk hl
  have G:=grid_reduction H.spreadneg (cert_edges H) (cert_face H) (cert_balanced H)
  exact G (i,k,l) (mem_grid.mpr ⟨hi,hk,hl⟩)

#print axioms cert_grid
end
end MathProofs.CorrelationGapBlockGridReduction
