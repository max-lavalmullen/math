import MathProofs.DecisionStoppingTimingGeneralSharp
namespace DecisionStoppingTiming.General
open Finset
noncomputable section

def ca0 (c:ℝ) (x:Fin 2):ℝ:=if x.val=0 then c else 1-2*c
def ca1 (c:ℝ) (x:Fin 2):ℝ:=if x.val=0 then c else 0
def cb0 (c:ℝ) (y:Fin 2):ℝ:=if y.val=0 then 1-c else 0
def cb1 (c:ℝ) (y:Fin 2):ℝ:=if y.val=0 then 0 else c

/-- Every point of the cost-specific sharp bound is realized by
a binary experiment (allowing zero conditional masses). -/
theorem cost_sharp_witness (c:ℝ) (C:0 ≤ c ∧ c ≤ 1/2):
    (∀ x,0 ≤ ca0 c x ∧ 0 ≤ ca1 c x) ∧
    (∀ y,0 ≤ cb0 c y ∧ 0 ≤ cb1 c y) ∧
    mass (ca0 c)=mass (cb0 c) ∧ mass (ca1 c)=mass (cb1 c) ∧
    mass (ca0 c)+mass (ca1 c)=1 ∧
    max (bayes (ca0 c) (ca1 c)) (bayes (cb0 c) (cb1 c)-c)=1-c ∧
    (∀ j₀ j₁:Fin 2→Fin 2→ℝ,Joint (ca0 c) (cb0 c) j₀→Joint (ca1 c) (cb1 c) j₁→
      payoff (ca0 c) (ca1 c) j₀ j₁ c selectivePlan=1-2*c^2) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x;fin_cases x <;> norm_num [ca0,ca1] <;> linarith [C.1,C.2]
  · intro y;fin_cases y <;> norm_num [cb0,cb1] <;> linarith [C.1,C.2]
  · norm_num [mass,Fin.sum_univ_two,ca0,cb0];ring
  · norm_num [mass,Fin.sum_univ_two,ca1,cb1]
  · norm_num [mass,Fin.sum_univ_two,ca0,ca1];ring
  · norm_num [bayes,Fin.sum_univ_two,ca0,ca1,cb0,cb1,max_eq_left (show 0 ≤ 1-2*c by linarith [C.2]),
      max_eq_left (show 0 ≤ 1-c by linarith [C.2]),max_eq_right C.1]
    have H:c+(1-2*c)=1-c:=by ring
    rw [H]
    all_goals ring
  · intro j₀ j₁ J₀ J₁
    have R₀:=J₀.2.1 0
    have R₁:=J₁.2.1 0
    have C₀:=J₀.2.2 1
    have C₁:=J₁.2.2 0
    norm_num [Fin.sum_univ_two,ca0,ca1,cb0,cb1] at R₀ R₁ C₀ C₁
    have N₀:=J₀.1 0 1
    have N₁:=J₁.1 0 0
    have M₀:=J₀.1 1 1
    have M₁:=J₁.1 1 0
    norm_num [payoff,Fin.sum_univ_two,ca0,ca1,selectivePlan,cellMass]
    ring_nf at *
    linarith only [R₀,R₁,C₀,C₁,N₀,N₁,M₀,M₁]

#print axioms cost_sharp_witness
end
end DecisionStoppingTiming.General
