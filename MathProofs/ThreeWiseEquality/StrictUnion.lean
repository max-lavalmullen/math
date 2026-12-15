import MathProofs.ThreeWiseFour.BoxCap

namespace MathProofs.ConcaveCoverage.Box
open scoped BigOperators
open Finset
open CorrelationGapAlmostIndependent
open CorrelationGapFinite (productLaw expect HasMarginals Admissible empty total hit weight)
noncomputable section

theorem best_d_low {x : RV} {d : ℝ} (hx : ∀ i,0≤x i ∧ x i≤1)
    (hd : Best x d) (hs : total x≤1) : d = ∏ i,x i := by
  obtain ⟨T,hT,rfl,hm⟩ := hd
  have all := even_atom_min_allOn x hx hs (by decide)
  have he := le_antisymm (hm _ all.1) (all.2 _ hT)
  rw [he]
  simp [productLaw,weight,allOn]

theorem best_full_low_score {x : RV} {d : ℝ} (hx : ∀ i,0≤x i ∧ x i≤1)
    (hd : Best x d) (hs : total x≤1) :
    expect (shift x d) (hit univ) = ParityBalance.gapScore x := by
  rw [expect_full_hit _ (best_is_independent hx hd).1.mass]
  simp only [shift,ParityShift,parity_noneOn,mul_one,best_d_low hx hd hs,ParityBalance.gapScore]
  have hh : productLaw x noneOn = ∏ i,(1-x i) := by simp [productLaw,weight,noneOn]
  rw [hh]
  ring

theorem best_full_strict {x : RV} {d : ℝ} (hx : ∀ i, 0≤x i ∧ x i≤1)
    (hd : Best x d) (hs : 0 < total x) (hn : ¬ ∀ i, x i=1/4) :
    (11/16:ℝ)*min (total x) 1 < expect (shift x d) (hit univ) := by
  by_cases hsmall : total x≤1
  · rw [min_eq_left hsmall,best_full_low_score hx hd hsmall]
    have h := ParityBalance.minimum_parity_score_formula 4 (by omega) x (total x) hx hsmall rfl
    by_cases ht : total x=1
    · rw [ht] at h ⊢
      have hne : 1 - (1 - (1:ℝ)/4)^4 + ((1:ℝ)/4)^4 ≠ ParityBalance.gapScore x := fun hh => hn (h.2.mp hh)
      have h' := lt_of_le_of_ne h.1 hne
      norm_num at h' ⊢
      exact h'
    · have hstrict : total x<1 := lt_of_le_of_ne hsmall ht
      have hprod : 0 < total x*(1-total x)*(5-total x) :=
        mul_pos (mul_pos hs (by linarith)) (by linarith)
      apply lt_of_lt_of_le _ h.1
      nlinarith only [hprod]
  · rw [min_eq_right (le_of_not_ge hsmall),mul_one]
    obtain ⟨T,hT,rfl,hm⟩ := hd
    obtain ⟨W,q,hW,hmin,rfl,hq,hall⟩ := attaining_shift x hx (by decide)
    have heq := le_antisymm (hm W hW) (hmin T hT)
    obtain ⟨p,hp,hl,he⟩ := high_total_full_hit_margin 4 (by omega) _ fourSharpAt x hx (lt_of_not_ge hsmall)
    simpa only [shift,heq] using hl.trans_le (he.trans (hall p hp univ))

#print axioms best_full_strict
end
end MathProofs.ConcaveCoverage.Box
