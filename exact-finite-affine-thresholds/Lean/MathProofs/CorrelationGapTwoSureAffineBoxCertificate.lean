import MathProofs.CorrelationGapTwoSureAffineRationalCertificate
namespace MathProofs.TwoSureAffineEnvelope
open Finset MeasureTheory intervalIntegral Set
open scoped Interval
noncomputable section
set_option maxHeartbeats 0

structure Rectangle where
  dl:ℚ
  dh:ℚ
  vl:ℚ
  vh:ℚ

def Rectangle.dc (b:Rectangle):ℚ:=(b.dl+b.dh)/2
def Rectangle.vc (b:Rectangle):ℚ:=(b.vl+b.vh)/2
def Rectangle.ed (b:Rectangle):ℚ:=(b.dh-b.dl)/2
def Rectangle.ev (b:Rectangle):ℚ:=(b.vh-b.vl)/2
def Rectangle.err (b:Rectangle):ℚ:=max b.ed (max (2*b.ev) (b.ed+b.ev))

def Rectangle.contains (b:Rectangle)(d v:ℝ):Prop:=
  (b.dl:ℝ)≤d ∧ d≤(b.dh:ℝ) ∧ (b.vl:ℝ)≤v ∧ v≤(b.vh:ℝ)

def leafCheck (b:Rectangle)(ss:List Segment):Bool:=
  coverCheck b.dl b.dh b.vh 0 ss &&
  decide (coverArea 0 ss<(173/1000:ℚ)*(1/2+b.vl))

def BoxBound (b:Rectangle):Prop:=
  ∀ (as:List ℝ), (∀a∈as,0≤a) → as.sum=1 →
    ∀ d v:ℝ,b.contains d v →
    (∫ p in (0:ℝ)..1,2*p*bernAvg p as (fun r=>strongTent r d v))<
      (173/1000:ℝ)*(1/2+v)

theorem leaf_sound (b:Rectangle)(ss:List Segment)(K:leafCheck b ss=true):
    BoxBound b:=by
  simp only [leafCheck,Bool.and_eq_true,decide_eq_true_eq] at K
  intro as A S d v H
  rcases H with ⟨dl,dh,vl,vh⟩
  have C:=cover_sound b.dl b.dh b.vh 0 ss K.1
  have C0:LineCover (fun r=>boxTent r (b.dl:ℝ) (b.dh:ℝ) (b.vh:ℝ)) 0 0 1 (coverArea 0 ss:ℚ):=by
    simpa using C
  have T {a b' area:ℝ}(L:LineCover (fun r=>boxTent r (b.dl:ℝ) (b.dh:ℝ) (b.vh:ℝ)) 0 a b' area):
      LineCover (fun r=>strongTent r d v) 0 a b' area:=by
    induction L with
    | nil a => exact LineCover.nil a
    | cons a t c g area a0 at' t1 dom tail ih =>
      apply LineCover.cons a t c g area a0 at' t1 _ ih
      intro r hr
      have P:=boxTent_dom r d v b.dl b.dh b.vh dl dh vh
      exact P.trans (dom r hr)
  have B:=lineCover_bound as A S (fun r=>strongTent r d v) 0 0 1 (coverArea 0 ss:ℚ) (T C0)
  norm_num at B
  have E0:(coverArea 0 ss:ℝ)<(((173/1000:ℚ)*(1/2+b.vl):ℚ):ℝ):=by exact_mod_cast K.2
  push_cast at E0
  have E:(coverArea 0 ss:ℝ)<(173/1000:ℝ)*(1/2+(b.vl:ℝ)):=by exact E0
  linarith only [B,E,vl]

def Rectangle.left (b:Rectangle):Rectangle:={b with dh:=b.dc}
def Rectangle.right (b:Rectangle):Rectangle:={b with dl:=b.dc}
def Rectangle.lower (b:Rectangle):Rectangle:={b with vh:=b.vc}
def Rectangle.upper (b:Rectangle):Rectangle:={b with vl:=b.vc}

theorem split_d (b:Rectangle)(L:BoxBound b.left)(R:BoxBound b.right):BoxBound b:=by
  intro as A S d v H
  rcases H with ⟨dl,dh,vl,vh⟩
  by_cases D:d≤(b.dc:ℝ)
  · exact L as A S d v ⟨dl,D,vl,vh⟩
  · exact R as A S d v ⟨le_of_not_ge D,dh,vl,vh⟩

theorem split_v (b:Rectangle)(L:BoxBound b.lower)(R:BoxBound b.upper):BoxBound b:=by
  intro as A S d v H
  rcases H with ⟨dl,dh,vl,vh⟩
  by_cases V:v≤(b.vc:ℝ)
  · exact L as A S d v ⟨dl,dh,vl,V⟩
  · exact R as A S d v ⟨dl,dh,le_of_not_ge V,vh⟩

#print axioms leaf_sound
#print axioms split_d
#print axioms split_v
end
end MathProofs.TwoSureAffineEnvelope
