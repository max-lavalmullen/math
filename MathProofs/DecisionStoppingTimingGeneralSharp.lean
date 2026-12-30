import MathProofs.DecisionStoppingTimingGeneralBound
namespace DecisionStoppingTiming.General
open Finset
noncomputable section

def a0 (e:ℝ) (x:Fin 2):ℝ:=if x.val=0 then 1/4+e else 1/2-e
def a1 (e:ℝ) (x:Fin 2):ℝ:=if x.val=0 then 1/4-e else e
def b0 (e:ℝ) (y:Fin 2):ℝ:=if y.val=0 then 3/4-e else e
def b1 (e:ℝ) (y:Fin 2):ℝ:=if y.val=0 then e else 1/4-e

def selectivePlan:Plan (Fin 2) (Fin 2) where
  stop0 x:=if x.val=0 then 0 else 1
  stop1 _:=0
  wait x:=if x.val=0 then 1 else 0
  terminal1 _ y:=if y.val=0 then 0 else 1
  nonneg0 x:=by fin_cases x <;> norm_num
  nonneg1 _:=le_rfl
  nonnegW x:=by fin_cases x <;> norm_num
  total x:=by fin_cases x <;> norm_num
  terminalBounds _ y:=by fin_cases y <;> norm_num

theorem marginals_valid (e:ℝ) (E:0 ≤ e ∧ e ≤ 1/8):
    (∀ x,0 ≤ a0 e x) ∧ (∀ x,0 ≤ a1 e x) ∧
    (∀ y,0 ≤ b0 e y) ∧ (∀ y,0 ≤ b1 e y) ∧
    mass (a0 e)=mass (b0 e) ∧ mass (a1 e)=mass (b1 e) ∧ mass (a0 e)+mass (a1 e)=1 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x;fin_cases x <;> norm_num [a0] <;> linarith [E.1,E.2]
  · intro x;fin_cases x <;> norm_num [a1] <;> linarith [E.1,E.2]
  · intro y;fin_cases y <;> norm_num [b0] <;> linarith [E.1,E.2]
  · intro y;fin_cases y <;> norm_num [b1] <;> linarith [E.1,E.2]
  all_goals norm_num [mass,Fin.sum_univ_two,a0,a1,b0,b1] <;> ring

theorem all_masses_positive (e:ℝ) (E:0 < e ∧ e < 1/8):
    (∀ x,0 < a0 e x ∧ 0 < a1 e x) ∧ (∀ y,0 < b0 e y ∧ 0 < b1 e y) := by
  constructor <;> intro x <;> fin_cases x <;> norm_num [a0,a1,b0,b1] <;> constructor <;> linarith [E.1,E.2]

theorem marginal_benchmark (e:ℝ) (E:0 ≤ e ∧ e ≤ 1/8):
    max (bayes (a0 e) (a1 e)) (bayes (b0 e) (b1 e)-(1/4-2*e))=3/4:=by
  norm_num [bayes,Fin.sum_univ_two,a0,a1,b0,b1]
  have A:(1/4-e:ℝ) ≤ 1/4+e:=by linarith [E.1]
  have B:e ≤ 1/2-e:=by linarith [E.2]
  have C:e ≤ 3/4-e:=by linarith [E.2]
  have D:e ≤ 1/4-e:=by linarith [E.2]
  rw [max_eq_left A,max_eq_left B,max_eq_left C,max_eq_right D]
  have H:(1/4+e)+(1/2-e)=(3:ℝ)/4:=by ring
  have J:(3/4-e)+(1/4-e)-(1/4-2*e)=(3:ℝ)/4:=by ring
  rw [H,J,max_self]

/-- A single common history-contingent plan guarantees the displayed
gain for every admissible fixed coupling. At e=0 the 1/8 ceiling is
attained, and e>0 gives positive marginal masses arbitrarily near it. -/
theorem selective_lower (e:ℝ) (E:0 ≤ e ∧ e ≤ 1/8)
    (j₀ j₁:Fin 2→Fin 2→ℝ) (J₀:Joint (a0 e) (b0 e) j₀) (J₁:Joint (a1 e) (b1 e) j₁):
    (7:ℝ)/8-2*e ≤ payoff (a0 e) (a1 e) j₀ j₁ (1/4-2*e) selectivePlan := by
  have R₀:=J₀.2.1 0
  have R₁:=J₁.2.1 0
  have C₀:=J₀.2.2 1
  have C₁:=J₁.2.2 0
  norm_num [Fin.sum_univ_two,a0,a1,b0,b1] at R₀ R₁ C₀ C₁
  have N₀:=J₀.1 1 1
  have N₁:=J₁.1 1 0
  norm_num [payoff,Fin.sum_univ_two,a0,a1,selectivePlan,cellMass]
  ring_nf at *
  linarith only [R₀,R₁,C₀,C₁,N₀,N₁]

theorem sharp_eighth (η:ℝ) (H:0 < η):
    ∃ e:ℝ,0 < e ∧ e < 1/8 ∧
      (∀ x,0 < a0 e x ∧ 0 < a1 e x) ∧ (∀ y,0 < b0 e y ∧ 0 < b1 e y) ∧
      ∃ j₀ j₁:Fin 2→Fin 2→ℝ, Joint (a0 e) (b0 e) j₀ ∧ Joint (a1 e) (b1 e) j₁ ∧
      ∀ j₀ j₁:Fin 2→Fin 2→ℝ, Joint (a0 e) (b0 e) j₀ → Joint (a1 e) (b1 e) j₁ →
         max (bayes (a0 e) (a1 e)) (bayes (b0 e) (b1 e)-(1/4-2*e))+1/8-η <
         payoff (a0 e) (a1 e) j₀ j₁ (1/4-2*e) selectivePlan := by
  let e:=min (η/4) (1/16)
  have E0:0 < e:=lt_min (by linarith) (by norm_num)
  have E1:e ≤ 1/16:=min_le_right _ _
  have E2:e ≤ η/4:=min_le_left _ _
  have E:0 ≤ e ∧ e ≤ 1/8:=⟨E0.le,by linarith⟩
  obtain ⟨A₀,A₁,B₀,B₁,T₀,T₁,_⟩:=marginals_valid e E
  obtain ⟨j₀,j₁,J₀,J₁,_⟩:=least_favorable_joint (a0 e) (a1 e) (b0 e) (b1 e) A₀ A₁ B₀ B₁ T₀ T₁
  refine ⟨e,E0,by linarith,(all_masses_positive e ⟨E0,by linarith⟩).1,
    (all_masses_positive e ⟨E0,by linarith⟩).2,j₀,j₁,J₀,J₁,?_⟩
  intro q₀ q₁ Q₀ Q₁
  rw [marginal_benchmark e E]
  have L:=selective_lower e E q₀ q₁ Q₀ Q₁
  linarith only [L,H,E2]

#print axioms selective_lower
#print axioms sharp_eighth
end
end DecisionStoppingTiming.General
