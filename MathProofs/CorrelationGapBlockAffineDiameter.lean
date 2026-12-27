import MathProofs.CorrelationGapBlockDiametralMixtures
namespace MathProofs.DiametralMixtures
open Finset
noncomputable section
set_option maxHeartbeats 600000
variable {α:Type*} [Fintype α]

def affineLaw (a b:α → ℝ)(g:ℝ):α → ℝ:=fun x=>a x*g+b x

theorem affine_line_bound (a b c d l r g:ℝ)
    (L:a*l+b≤c*l+d)(R:a*r+b≤c*r+d)(gl:l≤g)(gr:g≤r):
    a*g+b≤c*g+d:=by
  by_cases H:a≤c
  · have V:=mul_le_mul_of_nonneg_right H (sub_nonneg.mpr gl)
    linarith only [L,V]
  · have V:=mul_le_mul_of_nonneg_right (le_of_not_ge H) (sub_nonneg.mpr gr)
    linarith only [R,V]

theorem affine_score (s:α → Bool)(a b c d:α → ℝ)(g:ℝ):
    score s (affineLaw a b g) (affineLaw c d g)=
      score s a c*g+score s b d:=by
  unfold score affineLaw
  have E (x:α):sg s x*(a x*g+b x-(c x*g+d x))=
      (sg s x*(a x-c x))*g+sg s x*(b x-d x):=by ring
  simp_rw [E,sum_add_distrib,←sum_mul]
  ring

/-- Two endpoint rational inequalities certify the entire pairwise affine
diameter bound; no sign-breakpoint enumeration is required. -/
theorem affine_tv_upper (a b c d:α → ℝ)(m n l r g:ℝ)
    (L:tv (affineLaw a b l) (affineLaw c d l) ≤ m *l+n)
    (R:tv (affineLaw a b r) (affineLaw c d r) ≤ m *r+n)
    (gl:l≤g)(gr:g≤r):
    tv (affineLaw a b g) (affineLaw c d g) ≤ m *g+n:=by
  obtain ⟨s,S⟩:=score_attain (affineLaw a b g) (affineLaw c d g)
  have A:score s (affineLaw a b l) (affineLaw c d l) ≤ m *l+n:=
    (score_bound _ _ _).trans L
  have B:score s (affineLaw a b r) (affineLaw c d r) ≤ m *r+n:=
    (score_bound _ _ _).trans R
  rw [affine_score] at A B
  rw [←S,affine_score]
  exact affine_line_bound _ _ _ _ _ _ _ A B gl gr

/-- A common signed witness at two distinct endpoints certifies exact
diameter throughout the interval, combined with the upper certificate. -/
theorem affine_tv_exact (a b c d:α → ℝ)(s:α → Bool)(m n l r g:ℝ)
    (L:tv (affineLaw a b l) (affineLaw c d l) ≤ m *l+n)
    (R:tv (affineLaw a b r) (affineLaw c d r) ≤ m *r+n)
    (SL:score s (affineLaw a b l) (affineLaw c d l)=m*l+n)
    (SR:score s (affineLaw a b r) (affineLaw c d r)=m*r+n)
    (gl:l≤g)(gr:g≤r):
    tv (affineLaw a b g) (affineLaw c d g)=m*g+n:=by
  apply le_antisymm (affine_tv_upper a b c d m n l r g L R gl gr)
  have A:=affine_score s a b c d l
  have B:=affine_score s a b c d r
  have C:=affine_score s a b c d g
  rw [SL] at A
  rw [SR] at B
  have D:=affine_line_bound m n (score s a c) (score s b d) l r g A.le B.le gl gr
  rw [←C] at D
  exact D.trans (score_bound _ _ _)

/-- Rational finite-sum certificates transfer to actual real-valued
probability weights without floating-point evaluation. -/
def rationalTV {n:ℕ}(p q:Fin n → ℚ):ℚ:=(∑x,|p x-q x|)/2

theorem rational_tv_cast {n:ℕ}(p q:Fin n → ℚ):
    (rationalTV p q:ℝ)=tv (fun x=>(p x:ℝ)) (fun x=>(q x:ℝ)):=by
  simp [rationalTV,tv,Rat.cast_abs]

theorem rational_endpoint_bound {n:ℕ}(a b c d:Fin n → ℚ)(m k l:ℚ)
    (H:rationalTV (fun x=>a x*l+b x) (fun x=>c x*l+d x) ≤ m *l+k):
    tv (affineLaw (fun x=>(a x:ℝ)) (fun x=>(b x:ℝ)) (l:ℝ))
       (affineLaw (fun x=>(c x:ℝ)) (fun x=>(d x:ℝ)) (l:ℝ))≤(m:ℝ)*(l:ℝ)+(k:ℝ):=by
  have E:((rationalTV (fun x=>a x*l+b x) (fun x=>c x*l+d x)):ℝ)≤((m*l+k:ℚ):ℝ):=by exact_mod_cast H
  rw [rational_tv_cast] at E
  simpa [affineLaw] using E

#print axioms rational_tv_cast
#print axioms rational_endpoint_bound
#print axioms affine_tv_upper
#print axioms affine_tv_exact
end
end MathProofs.DiametralMixtures
