import MathProofs.OrderValueFourBernoulli.EqualFourWitness
namespace OrderValue
noncomputable section

/-- The worst-case problem cannot simply force the highest Bernoulli
probability to one by a monotonicity argument. -/
theorem equal_four_no_sure_reduction :
  h4F (eq4BernW (1/10)) (eq4BernW (1/2)) (eq4BernW (1/2)) (eq4BernW (1/2)) /
    r4F (eq4BernW (1/10)) (eq4BernW (1/2)) (eq4BernW (1/2)) (eq4BernW (1/2))=115/117 ∧
  h4F (eq4BernW (1/10)) (eq4BernW (1/2)) (eq4BernW (1/2)) eq4D /
    r4F (eq4BernW (1/10)) (eq4BernW (1/2)) (eq4BernW (1/2)) eq4D=995/1002 ∧
  (115:ℝ)/117 < 995/1002 := by
  norm_num [h4F,r4F,hF,avgF,pairF,eq4BernW,eq4D,max_def]

#print axioms equal_four_no_sure_reduction
end
end OrderValue
