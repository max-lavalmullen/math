import Mathlib.Tactic
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Y M A : Type} [Fintype J] [DecidableEq J] [Fintype Y] [Fintype A] [AddGroup A]
  [DecidableEq A]
abbrev Facts (J A:Type):=J→A

def dispatchPay (Q:J→Y→ℝ) (e:Y→Facts J A→M) (d:J→M→A)
    (i:J) (x:Facts J A):ℝ :=
  ∑ y,Q i y*(if d i (e y x)=x i then 1 else 0)

/-- Shared random shifts of facts; the encoder and decoder see the seed, not nature. -/
def shiftEncoder (e:Y→Facts J A→M) (s:Facts J A) : Y→Facts J A→M :=
  fun y x=>e y (x+s)
def shiftDecoder (d:J→M→A) (s:Facts J A) : J→M→A :=
  fun i m=>d i m-s i

theorem shift_pay_exact (Q:J→Y→ℝ) (e:Y→Facts J A→M) (d:J→M→A)
    (i:J) (x s:Facts J A) :
    dispatchPay Q (shiftEncoder e s) (shiftDecoder d s) i x =
      dispatchPay Q e d i (x+s) := by
  unfold dispatchPay shiftEncoder shiftDecoder
  simp only [Pi.add_apply,sub_eq_iff_eq_add]

/-- Averaging preserves every site pay under any fact vector, not only independent facts. -/
theorem shift_pay_average (Q:J→Y→ℝ) (e:Y→Facts J A→M) (d:J→M→A)
    (i:J) (x:Facts J A) :
    (∑ s:Facts J A,dispatchPay Q (shiftEncoder e s) (shiftDecoder d s) i x) =
      ∑ s:Facts J A,dispatchPay Q e d i s := by
  simp_rw [shift_pay_exact]
  let E:Facts J A≃Facts J A:=
    { toFun:=fun s=>x+s
      invFun:=fun s=>-x+s
      left_inv:=fun s=>by simp [←add_assoc]
      right_inv:=fun s=>by simp [←add_assoc] }
  exact Equiv.sum_comp E (dispatchPay Q e d i)

def iidSiteValue (Q:J→Y→ℝ) (e:Y→Facts J A→M) (d:J→M→A) (i:J):ℝ :=
  (∑ s:Facts J A,dispatchPay Q e d i s)/(Fintype.card (Facts J A):ℝ)
def randomizedPay (Q:J→Y→ℝ) (e:Y→Facts J A→M) (d:J→M→A)
    (i:J) (x:Facts J A):ℝ :=
  (∑ s:Facts J A,dispatchPay Q (shiftEncoder e s) (shiftDecoder d s) i x)/(Fintype.card (Facts J A):ℝ)

theorem shift_pay_independent (Q:J→Y→ℝ) (e:Y→Facts J A→M) (d:J→M→A)
    (i:J) (x:Facts J A) :
    randomizedPay Q e d i x=iidSiteValue Q e d i := by
  unfold randomizedPay iidSiteValue
  rw [shift_pay_average]

/-- Arbitrary dependence of fact vector and queried site, with prescribed marginal on the site,
does not change the expected payoff of the symmetrized protocol. -/
theorem joint_prior_invariance (Q:J→Y→ℝ) (e:Y→Facts J A→M) (d:J→M→A)
    (q:J→Facts J A→ℝ) (p:J→ℝ) (hp:∀ i,∑ x,q i x=p i) :
    (∑ i:J,∑ x:Facts J A,q i x*randomizedPay Q e d i x)=
      ∑ i:J,p i*iidSiteValue Q e d i := by
  apply sum_congr rfl;intro i _
  simp_rw [shift_pay_independent]
  rw [←sum_mul,hp]

#print axioms shift_pay_exact
#print axioms shift_pay_average
#print axioms shift_pay_independent
#print axioms joint_prior_invariance
end
end DecisionDispatch
