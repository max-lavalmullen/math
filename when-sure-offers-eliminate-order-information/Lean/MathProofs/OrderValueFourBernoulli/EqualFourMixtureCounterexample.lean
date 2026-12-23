import MathProofs.OrderValueFourBernoulli.EqualFourWitness
import MathProofs.OrderValueFourBernoulli.EqualFourLocalAlgebra
namespace OrderValue
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
private theorem fin3two_ne_zero : (2:Fin 3)≠0 := by decide
private theorem fin3two_ne_one : (2:Fin 3)≠1 := by decide

/-- A three-atom equal-mean law. It is the mixture of the unit-mean
Bernoulli laws with probabilities 17/20 and 1/10000 in weights 3/10,7/10. -/
def eq4MixedWit : Law 3 where
 p := fun i => if i=0 then 74493/100000 else if i=1 then 51/200 else 7/100000
 x := fun i => if i=0 then 0 else if i=1 then 20/17 else 10000
 pp := by intro i; fin_cases i <;> norm_num
 xp := by intro i; fin_cases i <;> norm_num
 mass := by norm_num [Fin.sum_univ_three,fin3two_ne_zero,fin3two_ne_one]
def eq4MixedB : Law 2 where
 p := fun i => if i=0 then 27/100 else 73/100
 x := fun i => if i=0 then 0 else 100/73
 pp := by intro i; fin_cases i <;> norm_num
 xp := by intro i; fin_cases i <;> norm_num
 mass := by norm_num [Fin.sum_univ_two]

theorem eq4_mixed_means :
 mu eq4MixedWit=1 ∧ mu eq4MixedB=1 ∧ mu counterZ=1 := by
 refine ⟨?_,?_,eq4_counter_mu⟩
 · norm_num [mu,eq4MixedWit,Fin.sum_univ_three,fin3two_ne_zero,fin3two_ne_one]
 · norm_num [mu,eq4MixedB,Fin.sum_univ_two]

theorem eq4_mixed_payoffs :
 h4F (stop eq4MixedB) (stop eq4MixedWit) (stop counterZ) (stop counterZ)=65268211/40000000 ∧
 r4F (stop eq4MixedB) (stop eq4MixedWit) (stop counterZ) (stop counterZ)=67297711/40000000 := by
 norm_num [h4F,r4F,hF,avgF,pairF,stop,eq4MixedWit,eq4MixedB,rare,counterZ,Fin.sum_univ_three,Fin.sum_univ_two,fin3two_ne_zero,fin3two_ne_one,max_def]

theorem eq4_mixed_beat_bernoulli :
 h4F (stop eq4MixedB) (stop eq4MixedWit) (stop counterZ) (stop counterZ)/
 r4F (stop eq4MixedB) (stop eq4MixedWit) (stop counterZ) (stop counterZ)=65268211/67297711 ∧
 (65268211:ℝ)/67297711<97/100 ∧ (97:ℝ)/100<eq4Rho (Real.sqrt 3) := by
 obtain ⟨H,R⟩ := eq4_mixed_payoffs
 rw [H,R]
 refine ⟨by norm_num,by norm_num,?_⟩
 unfold eq4Rho
 linarith only [eq4_candidate_rational_bounds.1]

#print axioms eq4_mixed_means
#print axioms eq4_mixed_payoffs
#print axioms eq4_mixed_beat_bernoulli
end
end OrderValue
