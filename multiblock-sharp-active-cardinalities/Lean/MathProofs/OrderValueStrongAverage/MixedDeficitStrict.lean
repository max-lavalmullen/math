import MathProofs.OrderValueStrongAverage.MixedCertificate
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section

theorem mixed_deficit_strict {m t:ℕ}(p q:Fin t→Fin m→ℚ)
    {F:ℝ→ℝ}{c:Fin m→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0<B)
    (strict:∀ x>0,F x<F 0+x)(i:Fin m)(act:B≤F (c i)):
    dot (mixedCoeff p q (.inl (.inl (.deficit i))))
      (value B (F B) (F 0) (fun j=>deficit F B (c j)) (fun j=>surplus F B (c j))
       (fun j=>subsetAvg univ (j.val+1) (subsetG M)))<0:=by
  have E:mixedCoeff p q (.inl (.inl (.deficit i)))=rowCoeff (Row.deficit i):=by
    funext k
    rw [mixedCoeff,extCoeff]
    exact rowCoeffFast_eq _ k
  rw [E,row_eval]
  exact deficit_row_strict hF muB strict (NNReal.coe_nonneg _) act
#print axioms mixed_deficit_strict
end
end StrongAverage
end HeterogeneousSure
end OrderValue
