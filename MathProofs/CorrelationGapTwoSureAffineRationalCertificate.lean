import MathProofs.CorrelationGapTwoSureAffineStrongIntegral
namespace MathProofs.TwoSureAffineEnvelope
open Finset Set
noncomputable section
set_option maxHeartbeats 0

abbrev QLine:=ℚ×ℚ
def ratLine (g:QLine)(x:ℚ):ℚ:=g.1*x+g.2
def castLine (g:QLine):Line:=(g.1,g.2)
def ratBlend (t:ℚ)(g h:QLine):QLine:=(t*g.1+(1-t)*h.1,t*g.2+(1-t)*h.2)
def ratParts (low:Bool)(l h v:ℚ)(i:Fin 4):QLine:=
  (![ (0,h),(1,-l),(-2,2*v),if low then (-3/2,v+h) else (-1,v)] : Fin 4 → QLine) i

theorem cast_ratLine (g:QLine)(x:ℚ):
    (ratLine g x:ℝ)=line (castLine g) x:=by simp [ratLine,line,castLine]
theorem cast_ratBlend (t:ℚ)(g h:QLine):
    castLine (ratBlend t g h)=blend t (castLine g) (castLine h):=by
  simp [castLine,ratBlend,blend]
theorem cast_ratParts (low:Bool)(l h v:ℚ)(i:Fin 4):
    castLine (ratParts low l h v i)=parts low l h v i:=by
  cases low <;> fin_cases i <;> norm_num [castLine,ratParts,parts]

structure Dual where
  i:Fin 4
  j:Fin 4
  t:ℚ

def dualCheck (low:Bool)(l h v a b:ℚ)(g:QLine)(w:Dual):Bool:=
  decide (0≤w.t ∧ w.t≤1 ∧
    ratLine (ratBlend w.t (ratParts low l h v w.i) (ratParts low l h v w.j)) a≤ratLine g a ∧
    ratLine (ratBlend w.t (ratParts low l h v w.i) (ratParts low l h v w.j)) b≤ratLine g b ∧
    0≤ratLine g a ∧ 0≤ratLine g b)

theorem dual_sound (low:Bool)(l h v a b:ℚ)(g:QLine)(w:Dual)
    (K:dualCheck low l h v a b g w=true)(r:ℝ)(ar:(a:ℝ)≤r)(rb:r≤(b:ℝ)):
    max 0 (branchMin low l h v r)≤line (castLine g) r:=by
  unfold dualCheck at K
  have H:=of_decide_eq_true K
  have T0:(0:ℝ)≤w.t:=by exact_mod_cast H.1
  have T1:(w.t:ℝ)≤1:=by exact_mod_cast H.2.1
  have A:((ratLine (ratBlend w.t (ratParts low l h v w.i) (ratParts low l h v w.j)) a:ℚ):ℝ)≤(ratLine g a:ℚ):=by exact_mod_cast H.2.2.1
  have B:((ratLine (ratBlend w.t (ratParts low l h v w.i) (ratParts low l h v w.j)) b:ℚ):ℝ)≤(ratLine g b:ℚ):=by exact_mod_cast H.2.2.2.1
  have C:(0:ℝ)≤(ratLine g a:ℚ):=by exact_mod_cast H.2.2.2.2.1
  have D:(0:ℝ)≤(ratLine g b:ℚ):=by exact_mod_cast H.2.2.2.2.2
  simp only [cast_ratLine,cast_ratBlend,cast_ratParts] at A B C D
  exact branch_line_certificate low l h v a b r (castLine g) w.i w.j w.t ar rb T0 T1 A B C D

def checkSide (low:Bool)(l h v a b:ℚ)(g:QLine)(w:Option Dual):Bool:=
  if b<a then true else
  match w with
  | none=>false
  | some z=>dualCheck low l h v a b g z

structure Segment where
  stop:ℚ
  support:QLine
  low:Option Dual
  high:Option Dual

def segmentCheck (l h v a:ℚ)(s:Segment):Bool:=
  decide (0≤a ∧ a≤s.stop ∧ s.stop≤1) &&
  checkSide true l h v 0 (min 1 (2*h)) s.support s.low &&
  checkSide false l h v (max 0 (2*h)) 1 s.support s.high

theorem side_sound (low:Bool)(l h v a b:ℚ)(g:QLine)(w:Option Dual)
    (K:checkSide low l h v a b g w=true)(r:ℝ)(ar:(a:ℝ)≤r)(rb:r≤(b:ℝ)):
    max 0 (branchMin low l h v r)≤line (castLine g) r:=by
  unfold checkSide at K
  have AB:a≤b:=by exact_mod_cast ar.trans rb
  rw [if_neg (not_lt.mpr AB)] at K
  cases w with
  | none=>simp at K
  | some z=>exact dual_sound low l h v a b g z K r ar rb

theorem segment_sound (l h v a:ℚ)(s:Segment)(K:segmentCheck l h v a s=true):
    (0:ℝ)≤a ∧ (a:ℝ)≤s.stop ∧ (s.stop:ℝ)≤1 ∧
      ∀r∈Icc (0:ℝ) 1,boxTent r l h v≤line (castLine s.support) r:=by
  simp only [segmentCheck,Bool.and_eq_true,decide_eq_true_eq] at K
  rcases K with ⟨⟨⟨a0,ab,b1⟩,L⟩,H⟩
  refine ⟨by exact_mod_cast a0,by exact_mod_cast ab,by exact_mod_cast b1,?_⟩
  intro r hr
  by_cases R:r≤2*(h:ℝ)
  · rw [branch_low _ _ _ _ R]
    apply side_sound true l h v 0 (min 1 (2*h)) s.support s.low L r
    · simpa using hr.1
    · push_cast
      exact le_min hr.2 R
  · have R':2*(h:ℝ)≤r:=le_of_not_ge R
    rw [branch_high _ _ _ _ R']
    apply side_sound false l h v (max 0 (2*h)) 1 s.support s.high H r
    · push_cast
      exact max_le hr.1 R'
    · simpa using hr.2

def ratArea (g:QLine)(a b:ℚ):ℚ:=
  2*g.1*(b^3-a^3)/3+g.2*(b^2-a^2)

theorem cast_ratArea (g:QLine)(a b:ℚ):
    (ratArea g a b:ℝ)=lineArea (castLine g) a b:=by
  simp [ratArea,lineArea,castLine]

def coverCheck (l h v:ℚ)(a:ℚ)(ss:List Segment):Bool:=
  match ss with
  | []=>decide (a=1)
  | s::ts=>segmentCheck l h v a s && coverCheck l h v s.stop ts
def coverArea (a:ℚ)(ss:List Segment):ℚ:=
  match ss with
  | []=>0
  | s::ts=>ratArea s.support a s.stop+coverArea s.stop ts

theorem cover_sound (l h v a:ℚ)(ss:List Segment)(K:coverCheck l h v a ss=true):
    LineCover (fun r=>boxTent r l h v) 0 a 1 (coverArea a ss:ℚ):=by
  induction ss generalizing a with
  | nil =>
    simp [coverCheck] at K
    subst a
    simpa [coverArea] using (LineCover.nil (f:=fun r=>boxTent r l h v) (E:=0) 1)
  | cons s ts ih =>
    simp only [coverCheck,Bool.and_eq_true] at K
    obtain ⟨a0,ab,b1,dom⟩:=segment_sound l h v a s K.1
    have H:=ih s.stop K.2
    simp only [coverArea,Rat.cast_add,cast_ratArea]
    apply LineCover.cons _ _ _ _ _ a0 ab b1 _ H
    intro r hr
    simpa using dom r hr

#print axioms dual_sound
#print axioms cover_sound
end
end MathProofs.TwoSureAffineEnvelope
