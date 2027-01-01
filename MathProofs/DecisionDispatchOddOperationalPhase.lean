import MathProofs.DecisionDispatchOddCompletePhase
import MathProofs.DecisionDispatchOddOperational
namespace DecisionDispatch
open Finset
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
/-- Complete operational classification for the last two incomplete marginal
orders in odd dimension, including isolated reentrant roots. -/
theorem odd_high_order_operational_phase (m k:ℕ) (r d:ℝ) (hn:Fintype.card J=2*m+1)
    (hm:2 ≤ m) (hk:2*m-2 ≤ k) (hku:k < 2*m) (hr:0 ≤ r) (hd:0 ≤ d)
    (mass:d+(2*m+1:ℕ)*r=1) (i:J):
    (∀ p:(J→Bool)→ℝ,(∀ x,0 ≤ p x)→(∑ x,p x=1)→marginalUniform p (fun x i=>x i) k→
      ∀ (e:J→(J→Bool)→Bool) (dec:J→Bool→Bool),
      dispatchSuccess p (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) (fun x i=>x i) e dec
        ≤ (1+iidSlice (J:=J) r d)/2) ↔
      1/2 ≤ d+r ∨ ∃ L:ℕ,2 ≤ L ∧ L < m ∧ d+r=oddRoot (2*m+1:ℕ) L:=by
  rw [←odd_top_coefficient_zero_iff m r d hn hm hr hd mass i]
  have M:d+(Fintype.card J:ℝ)*r=1:=by rw [hn];exact mass
  have P:0<Fintype.card J:=by omega
  have K:2<(Fintype.card J:ℝ):=by exact_mod_cast (show 2<Fintype.card J by omega)
  constructor
  · intro H
    obtain ⟨p,pn,ps,pm,e,dec,E⟩:=odd_high_order_marginal_attained m k hn (by omega) hku (by omega) r d M i
    have D:=H p pn ps pm e dec
    rw [E] at D
    have V:max (-walshCoeff (factScore r d) (omitSet i))
      ((Fintype.card J:ℝ)/((Fintype.card J:ℝ)-2)*walshCoeff (factScore r d) (omitSet i)) ≤ 0:=by linarith
    have A:=le_trans (le_max_left _ _) V
    have B:=le_trans (le_max_right _ _) V
    have Q:0<(Fintype.card J:ℝ)/((Fintype.card J:ℝ)-2):=div_pos (by linarith) (by linarith)
    exact le_antisymm (nonpos_of_mul_nonpos_right B Q) (by linarith)
  · intro Z p pn ps pm e dec
    have H:WalshClass (lowFamily k) p (fun x i=>x i):=⟨pn,ps,fun S hS=>
      (marginal_moment_equivalence p (fun x i=>x i) k ps).mp pm S ((low_family_membership k S).mp hS).1 ((low_family_membership k S).mp hS).2⟩
    apply moment_LP_upper (lowFamily k) (low_family_singletons k (by omega)) p (fun x i=>x i) r d (iidSlice (J:=J) r d) P M H ?_ e dec
    intro u hu
    have V:=odd_known_score_upper m k hn (by omega) hk u hu.1 hu.2.1 ((low_class_iff k u hu.1 hu.2.1).mp hu) r d i
    simpa [Z] using V
#print axioms odd_high_order_operational_phase
end
end DecisionDispatch
