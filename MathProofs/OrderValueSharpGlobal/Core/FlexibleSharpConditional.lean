import MathProofs.OrderValueSharpGlobal.Core.FlexibleCenteredStrictAll
import MathProofs.OrderValueSharpGlobal.Core.MixedSharpConditional
import MathProofs.OrderValueRareInfimum
namespace SharpIntervals
open OrderValue OrderValueDyadic
noncomputable section

/-- An exact greatest lower bound, pending only the mixed cover root. -/
theorem finite_order_ratio_glb_of_mixed_cover_flexible (root : FlexibleCoverBox unit) :
    IsGLB finiteOrderRatios optRetain := by
  constructor
  · intro r hr
    obtain ⟨n,m,l,X,Y,Z,hR,rfl⟩ := hr
    have H := all_mixed_sharp_policy_flexible X Y Z root
    rw [revealedThree_value,hiddenThree_value] at H
    change (4/(4+(200-16*Real.sqrt 102)/217))*R3 X Y Z≤H3 X Y Z at H
    rw [sharp_candidate_retention_constant,←optRetain] at H
    exact (le_div_iff₀ hR).mpr H
  · intro c hc
    by_contra! h
    obtain ⟨X,Y,hR,H⟩ := rare_family_approaches (c-optRetain) (sub_pos.mpr h)
    have h' : H3 X Y counterZ<c*R3 X Y counterZ := by simpa only [add_sub_cancel] using H
    have mem : H3 X Y counterZ/R3 X Y counterZ ∈ finiteOrderRatios :=
      ⟨2,2,1,X,Y,counterZ,hR,rfl⟩
    exact (not_lt_of_ge (hc mem)) ((div_lt_iff₀ hR).mpr h')

theorem finite_order_infimum_not_attained_flexible (root : FlexibleCoverBox unit) :
    optRetain ∉ finiteOrderRatios := by
  intro hr
  obtain ⟨n,m,l,X,Y,Z,hR,H⟩ := hr
  have P := all_mixed_strict_flexible X Y Z hR root
  change (4/(4+(200-16*Real.sqrt 102)/217))*R3 X Y Z<H3 X Y Z at P
  rw [sharp_candidate_retention_constant,←optRetain] at P
  have e := (eq_div_iff hR.ne').mp H
  linarith only [P,e]

#print axioms finite_order_ratio_glb_of_mixed_cover_flexible
#print axioms finite_order_infimum_not_attained_flexible
end
end SharpIntervals
