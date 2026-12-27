import MathProofs.CorrelationGapBlockMinimumRigidityBridge
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 0

def massN {L n:ℕ}(c:Fin n→SortedGrid L)(w:Fin n→ℝ)(x:SortedGrid L):ℝ:=
  ∑i,w i*pointMass (c i) x

theorem massN_eval {L n:ℕ}(c:Fin n→SortedGrid L)(inj:Function.Injective c)(w:Fin n→ℝ)(j:Fin n):
    massN c w (c j)=w j:=by
  unfold massN pointMass
  have E:∀i,c j=c i↔j=i:=fun i=>inj.eq_iff
  simp_rw [E]
  simp

theorem massN_outside {L n:ℕ}(c:Fin n→SortedGrid L)(w:Fin n→ℝ)(x:SortedGrid L)(H:∀i,x≠c i):
    massN c w x=0:=by simp [massN,pointMass,H]

theorem massN_weighted_sum {L n:ℕ}(c:Fin n→SortedGrid L)(w:Fin n→ℝ)(f:SortedGrid L→ℝ):
    ∑x,massN c w x*f x=∑i,w i*f (c i):=by
  unfold massN
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [mul_assoc,←mul_sum,pointMass_sum_mul]

theorem massN_eq_of_support {L n:ℕ}(p:SortedGrid L→ℝ)(c:Fin n→SortedGrid L)
    (inj:Function.Injective c)(w:Fin n→ℝ)(supp:∀x,(∀i,x≠c i)→p x=0)(vals:∀i,p (c i)=w i):
    p=massN c w:=by
  funext x
  by_cases H:∃i,x=c i
  · obtain ⟨i,rfl⟩:=H
    rw [massN_eval c inj w i]
    exact vals i
  · have K:∀i,x≠c i:=by intro i E;exact H ⟨i,E⟩
    rw [supp x K,massN_outside c w x K]

theorem minimum_support_set {L n:ℕ}(hL:0< L)(z:Coeff)(he:0< z.e)
    (q:Law (Ground 3 L))(hq:IsPI q (fun _=>1/3))
    (c:Fin n→SortedGrid L)
    (neg:∀x:SortedGrid L,z.R (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2≤ 0)
    (contact:∀x:SortedGrid L,z.R (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2=0→∃i,x=c i)
    (E:expect q coverage=exactGridValue L z):
    ∀x,(∀i,x≠c i)→ gridProb q x=0:=by
  intro x out
  apply minimum_support hL z he q hq neg E x
  have Z:z.R (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2≠ 0:=by
    intro N
    obtain ⟨i,I⟩:=contact x N
    exact out i I
  exact lt_of_le_of_ne (neg x) Z

theorem minimum_from_massN {L n:ℕ}(hL:0< L)(z:Coeff)(he:0< z.e)
    (q:Law (Ground 3 L))(hq:IsPI q (fun _=>1/3))
    (c:Fin n→SortedGrid L)(w:Fin n→ℝ)
    (zero:∀i,z.R (toTriple (c i)).1 (toTriple (c i)).2.1 (toTriple (c i)).2.2=0)
    (E:gridProb q=massN c w):
    expect q coverage=exactGridValue L z:=by
  have H:=gridCost_gap hL z he q hq
  rw [E,massN_weighted_sum] at H
  have Z:∀i,gridCost z (c i)=0:=by
    intro i
    unfold gridCost
    rw [zero i,zero_div]
  simp_rw [Z,mul_zero,sum_const_zero] at H
  linarith

theorem massN_nonneg {L n:ℕ}(c:Fin n→SortedGrid L)(w:Fin n→ℝ)(wn:∀i,0≤ w i)(x:SortedGrid L):
    0≤ massN c w x:=by
  unfold massN
  exact sum_nonneg (fun i _=>mul_nonneg (wn i) (by unfold pointMass;split_ifs <;> norm_num))

#print axioms massN_eq_of_support
#print axioms minimum_support_set
#print axioms minimum_from_massN
end
end MathProofs.CorrelationGapBlockGridReduction
