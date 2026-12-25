import MathProofs.CorrelationGapBlockCountExceptional
import MathProofs.CorrelationGapBlockCountGridLaw
import MathProofs.CorrelationGapBlockSegmentTV
namespace MathProofs.CorrelationGapBlockGridReduction.Small12
open Finset hiding expect
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

structure IntCert where
  scale : ℤ
  f : Fin 5 → ℤ
  y : Fin 5 → ℤ
  top : ℤ
def intSum (i j k:ℤ):ℤ:=i+j+k
def intSq (i j k:ℤ):ℤ:=i*i+j*j+k*k
def intCross (i j k:ℤ):ℤ:=i*j+j*k+k*i
def intResidual (i j k:ℤ):ℤ:=1440-304*intSum i j k+16*intSq i j k+42*intCross i j k-9*i*j*k
def intScore (d:IntCert)(i j k:ℕ):ℤ:=
  if (i,j,k)=(0,0,9) then d.f 0
  else if (i,j,k)=(0,0,10) then d.f 1
  else if (i,j,k)=(4,4,4) then d.f 2
  else if (i,j,k)=(3,4,4) then d.f 3
  else if (i,j,k)=(12,12,12) then d.f 4
  else d.scale/2
def intBound (d:IntCert)(i j k:ℕ):ℤ:=
  d.y 0 + d.y 1*intSum i j k + d.y 2*intSq i j k +
  d.y 3*intCross i j k + d.y 4*intResidual i j k
def gridList : List (Fin 13 × Fin 13 × Fin 13) :=
  (List.finRange 13).flatMap (fun i =>
    (List.finRange 13).flatMap (fun j =>
      (List.finRange 13).filterMap (fun k =>
        if i.val ≤ j.val ∧ j.val ≤ k.val then some (i,j,k) else none)))
theorem gridList_mem (i j k:Fin 13)(h:i.val ≤ j.val)(h':j.val ≤ k.val):
    (i,j,k) ∈ gridList := by
  simp [gridList,List.mem_flatMap,List.mem_filterMap]; exact ⟨h,h'⟩
def checkGrid (d:IntCert):Bool:=gridList.all (fun v =>
  decide (intScore d v.1.val v.2.1.val v.2.2.val ≤
    intBound d v.1.val v.2.1.val v.2.2.val))
def checkMeta (d:IntCert):Bool:=decide (0<d.scale ∧ d.scale%2=0 ∧
  d.y 0+12*d.y 1+56*d.y 2+48*d.y 3≤d.top ∧
  d.y 4*9*12^3*7≤d.scale*29744 ∧
  d.top*1377 = max (136*d.f 0+1224*d.f 2+17*d.f 4)
      (108*d.f 1+1035*d.f 2+216*d.f 3+18*d.f 4))
theorem checkGrid_sound (d:IntCert)(H:checkGrid d=true)(i j k:Fin 13)
    (h:i.val≤j.val)(h':j.val≤k.val):
    intScore d i.val j.val k.val ≤ intBound d i.val j.val k.val:=by
  unfold checkGrid at H
  have E := (List.all_eq_true.mp H) (i,j,k) (gridList_mem i j k h h')
  exact of_decide_eq_true E
def mask (u:Fin 32)(i:Fin 5):Bool:=Nat.testBit u.val i.val
def intSign (u:Fin 32)(i:Fin 5):ℤ:=if mask u i then 1 else -1
def intSlope (u:Fin 32):ℤ:=
  -136*intSign u 0+108*intSign u 1-189*intSign u 2+216*intSign u 3+intSign u 4
def checkSingle (d:IntCert)(u:Fin 32):Bool:=
  (List.finRange 5).all (fun i=>decide (2*d.f i=d.scale*intSign u i))
def checkPair (d:IntCert)(u v:Fin 32):Bool:=
  (List.finRange 5).all (fun i=>decide (2*d.f i*(intSlope u-intSlope v)=
    d.scale*(-intSlope v*intSign u i+intSlope u*intSign v i)))
theorem checkSingle_sound (d:IntCert)(u:Fin 32)(H:checkSingle d u=true)(i:Fin 5):
    2*d.f i=d.scale*intSign u i:=by
  exact of_decide_eq_true ((List.all_eq_true.mp H) _ (by simp))
theorem checkPair_sound (d:IntCert)(u v:Fin 32)(H:checkPair d u v=true)(i:Fin 5):
    2*d.f i*(intSlope u-intSlope v)=
    d.scale*(-intSlope v*intSign u i+intSlope u*intSign v i):=by
  exact of_decide_eq_true ((List.all_eq_true.mp H) _ (by simp))
theorem mask_surj (f:Fin 5→Bool):∃u:Fin 32,mask u=f:=by
  revert f
  decide
#print axioms checkGrid_sound
#print axioms mask_surj
end MathProofs.CorrelationGapBlockGridReduction.Small12
