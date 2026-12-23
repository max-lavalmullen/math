import MathProofs.OrderValueFourOfferElevenPoint
namespace TwoSureSharp
open OrderValue
open scoped BigOperators
noncomputable section

def sure (t : ℝ) : ℝ := max 1 t
@[simp] theorem sure_zero : sure 0=1 := by norm_num [sure]
@[simp] theorem sure_one : sure 1=1 := by norm_num [sure]
theorem sure_id (t : ℝ) (h : 1≤t) : sure t=t := max_eq_right h

def Hform (A B : ℝ→ℝ) (x y : ℝ) :=
  A (1+2*y/3)+B (1+2*x/3)+2/3*(A (1+y/2)+B (1+x/2)+(2+x+y)/2)
def Rform (A B : ℝ→ℝ) (x y : ℝ) := 2+x+y+A (1+y)+B (1+x)

theorem two_sure_H (A B : ℝ→ℝ) (A0 : A 0=1) (B0 : B 0=1)
    (Ag : ∀ t,1≤A t) (Bg : ∀ t,1≤B t) :
  4*h4F A B sure sure=Hform A B (A 1-1) (B 1-1) := by
  have dA : sure (A 1)=A 1 := sure_id _ (Ag 1)
  have dB : sure (B 1)=B 1 := sure_id _ (Bg 1)
  have avgAB : sure ((A 1+B 1)/2)=(A 1+B 1)/2 := sure_id _ (by linarith [Ag 1,Bg 1])
  have avgA : sure ((A 1+1)/2)=(A 1+1)/2 := sure_id _ (by linarith [Ag 1])
  have avgB : sure ((B 1+1)/2)=(B 1+1)/2 := sure_id _ (by linarith [Bg 1])
  have avgAs : sure ((1+A 1)/2)=(1+A 1)/2 := sure_id _ (by linarith [Ag 1])
  have avgBs : sure ((1+B 1)/2)=(1+B 1)/2 := sure_id _ (by linarith [Bg 1])
  have triA : hF A sure sure=(1+2*(A 1-1)/3) := by
    unfold hF avgF pairF
    simp only [A0,sure_zero,sure_one,dA,avgA,avgAs,show (1+1:ℝ)/2=1 by norm_num]
    ring
  have triB : hF B sure sure=(1+2*(B 1-1)/3) := by
    unfold hF avgF pairF
    simp only [B0,sure_zero,sure_one,dB,avgB,avgBs,show (1+1:ℝ)/2=1 by norm_num]
    ring
  have triAB : hF A B sure=(A (1+(B 1-1)/2)+B (1+(A 1-1)/2)+(A 1+B 1)/2)/3 := by
    unfold hF avgF pairF
    simp only [A0,B0,sure_zero,sure_one,dA,dB,avgAB]
    rw [show (B 1+1)/2=1+(B 1-1)/2 by ring, show (1+A 1)/2=1+(A 1-1)/2 by ring]
  have triABge : 1≤hF A B sure := by
    rw [triAB]; linarith [Ag (1+(B 1-1)/2), Bg (1+(A 1-1)/2),Ag 1,Bg 1]
  unfold h4F Hform
  rw [triA,triB,sure_id _ triABge,triAB]
  ring

theorem two_sure_R (A B : ℝ→ℝ) (A0 : A 0=1) (B0 : B 0=1)
    (Ag : ∀ t,1≤A t) (Bg : ∀ t,1≤B t) :
  4*r4F A B sure sure=Rform A B (A 1-1) (B 1-1) := by
  have da (t : ℝ) : sure (A t)=A t := sure_id _ (Ag t)
  have db (t : ℝ) : sure (B t)=B t := sure_id _ (Bg t)
  unfold r4F pairF Rform
  simp only [A0,B0,sure_zero,sure_one,da,db]
  rw [show 1+(B 1-1)=B 1 by ring,show 1+(A 1-1)=A 1 by ring]
  ring

theorem stop_at_zero {n} (X : Law n) : stop X 0=mu X := by
  unfold stop mu; exact Finset.sum_congr rfl fun i _=>by rw [max_eq_left (X.xp i)]
theorem stop_lip_right {n} (X : Law n) (s t : ℝ) (hst : s≤t) : stop X t≤stop X s+(t-s) := by
  have H : stop X t≤∑ i,X.p i*(max (X.x i) s+(t-s)) := by
    unfold stop
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (X.pp i)
    apply max_le
    · linarith only [le_max_left (X.x i) s,hst]
    · linarith only [le_max_right (X.x i) s]
  simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,X.mass,one_mul] at H
  exact H

theorem stop_lower_line {n} (X : Law n) (m : mu X=1) (t : ℝ) (ht : 1≤t) :
  1+(stop X 1-1)*t≤stop X t := by
  have H := put_scale X 1 t (by norm_num) ht
  rw [m] at H
  nlinarith only [H]
#print axioms two_sure_H
#print axioms two_sure_R
#print axioms stop_lip_right
#print axioms stop_lower_line
end
end TwoSureSharp
