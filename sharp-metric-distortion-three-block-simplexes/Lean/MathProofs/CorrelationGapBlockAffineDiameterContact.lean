import MathProofs.CorrelationGapBlockAffineDiameter
namespace MathProofs.DiametralMixtures
open Finset
noncomputable section
set_option maxHeartbeats 600000
variable {α:Type*} [Fintype α]

/-- Equality in the signed variation bound means that every coordinate
difference agrees with the selected sign (zero allows either sign). -/
theorem signed_tv_iff (s:α→Bool)(p q:α→ℝ):
    score s p q=tv p q ↔ ∀x,if s x then q x ≤ p x else p x ≤ q x:=by
  constructor
  · intro E
    let d:α→ℝ:=fun x=>|p x-q x|-sg s x*(p x-q x)
    have dn(i:α):0 ≤ d i:=by
      cases H:s i
      · simp [d,sg,H];linarith only [neg_le_abs (p i-q i)]
      · simp [d,sg,H];linarith only [le_abs_self (p i-q i)]
    have Z:∑i,d i=0:=by
      unfold score tv at E
      simp only [d,sum_sub_distrib]
      linarith
    intro x
    have H:d x ≤ ∑i,d i:=single_le_sum (fun i _=>dn i) (mem_univ x)
    rw [Z] at H
    have T:d x=0:=le_antisymm H (dn x)
    cases S:s x
    · simp [d,sg,S] at T ⊢
      linarith only [T,le_abs_self (p x-q x)]
    · simp [d,sg,S] at T ⊢
      linarith only [T,neg_le_abs (p x-q x)]
  · intro H
    unfold score tv
    congr 1
    apply sum_congr rfl
    intro i _
    have F:=H i
    cases E:s i
    · simp [E] at F
      simp [sg,E,abs_of_nonpos (sub_nonpos.mpr F)]
    · simp [E] at F
      simp [sg,E,abs_of_nonneg (sub_nonneg.mpr F)]

/-- A signed affine minorant touching its affine upper line at an interior
point must be identical to that upper line. -/
theorem affine_contact (a b c d l r g:ℝ)
    (L:a*l+b ≤ c*l+d)(R:a*r+b ≤ c*r+d)(gl:l<g)(gr:g<r)
    (E:a*g+b=c*g+d):a=c∧b=d:=by
  have K:a=c:=by
    rcases lt_trichotomy a c with H|H|H
    · have T:=mul_pos (sub_pos.mpr H) (sub_pos.mpr gl)
      exfalso
      nlinarith only [T,L,E]
    · exact H
    · have T:=mul_pos (sub_pos.mpr H) (sub_pos.mpr gr)
      exfalso
      nlinarith only [T,R,E]
  exact ⟨K,by rw [K] at E;linarith⟩

/-- An interior diameter contact forces both endpoint TV bounds to be
tight and a single common sign to be valid at both endpoints. -/
theorem affine_tv_contact (a b c d:α→ℝ)(m n l r g:ℝ)
    (L:tv (affineLaw a b l) (affineLaw c d l) ≤ m*l+n)
    (R:tv (affineLaw a b r) (affineLaw c d r) ≤ m*r+n)
    (gl:l<g)(gr:g<r)
    (E:tv (affineLaw a b g) (affineLaw c d g)=m*g+n):
    ∃s:α→Bool,
      score s (affineLaw a b l) (affineLaw c d l)=m*l+n∧
      score s (affineLaw a b r) (affineLaw c d r)=m*r+n∧
      tv (affineLaw a b l) (affineLaw c d l)=m*l+n∧
      tv (affineLaw a b r) (affineLaw c d r)=m*r+n:=by
  obtain ⟨s,S⟩:=score_attain (affineLaw a b g) (affineLaw c d g)
  have SL:= (score_bound s (affineLaw a b l) (affineLaw c d l)).trans L
  have SR:= (score_bound s (affineLaw a b r) (affineLaw c d r)).trans R
  rw [E,affine_score] at S
  rw [affine_score] at SL SR
  obtain ⟨A,B⟩:=affine_contact _ _ m n l r g SL SR gl gr S
  have X:score s (affineLaw a b l) (affineLaw c d l)=m*l+n:=by rw [affine_score,A,B]
  have Y:score s (affineLaw a b r) (affineLaw c d r)=m*r+n:=by rw [affine_score,A,B]
  refine ⟨s,X,Y,le_antisymm L ?_,le_antisymm R ?_⟩
  · rw [←X];exact score_bound _ _ _
  · rw [←Y];exact score_bound _ _ _

/-- A coordinate sign reversal across the interval endpoints rules out
interior diameter equality, even if both endpoints individually attain it. -/
theorem affine_reversal_excludes (a b c d:α→ℝ)(m n l r g:ℝ)
    (L:tv (affineLaw a b l) (affineLaw c d l) ≤ m*l+n)
    (R:tv (affineLaw a b r) (affineLaw c d r) ≤ m*r+n)
    (gl:l<g)(gr:g<r)
    (rev:∃x,((affineLaw a b l x)-(affineLaw c d l x))*((affineLaw a b r x)-(affineLaw c d r x))<0):
    tv (affineLaw a b g) (affineLaw c d g) < m *g+n:=by
  have U:=affine_tv_upper a b c d m n l r g L R gl.le gr.le
  apply lt_of_le_of_ne U
  intro E
  obtain ⟨s,X,Y,TL,TR⟩:=affine_tv_contact a b c d m n l r g L R gl gr E
  rw [←TL] at X
  rw [←TR] at Y
  obtain ⟨x,Z⟩:=rev
  have X0:=(signed_tv_iff s _ _).mp X x
  have Y0:=(signed_tv_iff s _ _).mp Y x
  cases S:s x
  · simp [S] at X0 Y0
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr X0) (sub_nonpos.mpr Y0))) Z
  · simp [S] at X0 Y0
    exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr X0) (sub_nonneg.mpr Y0))) Z

theorem affine_strict_inside (a b l r g:ℝ)(L:0 ≤ a*l+b)(R:0 ≤ a*r+b)
    (one:0 < a*l+b∨0 < a*r+b)(gl:l<g)(gr:g<r):0 < a*g+b:=by
  have U:=affine_line_bound 0 0 a b l r g (by simpa using L) (by simpa using R) gl.le gr.le
  have U':0 ≤ a*g+b:=by simpa using U
  apply lt_of_le_of_ne U'
  intro Z
  have H:=affine_contact 0 0 a b l r g (by simpa using L) (by simpa using R) gl gr (by simpa using Z)
  rcases one with A|B
  · rw [←H.1,←H.2] at A;linarith
  · rw [←H.1,←H.2] at B;linarith

#print axioms signed_tv_iff
#print axioms affine_contact
#print axioms affine_tv_contact
#print axioms affine_reversal_excludes
#print axioms affine_strict_inside
end
end MathProofs.DiametralMixtures
