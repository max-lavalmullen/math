import MathProofs.CorrelationGapAlmostIndependentLaws
import MathProofs.CorrelationGapFiniteLowMassSharp
import Mathlib.Algebra.BigOperators.Fin

namespace MathProofs.CorrelationGapAlmostIndependent
open scoped BigOperators
open MathProofs.CorrelationGapFinite (productLaw weight hit expect total)
noncomputable section

private theorem pair_le_complements {u v : ℝ} (h : u + v ≤ 1) :
    u*v ≤ (1-u)*(1-v) := by linarith only [h]

/-- On four coordinates of total at most one, the least even atom of the
product law is the all-present atom. Zero or one marginals are allowed. -/
theorem four_allOn_min_even (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hs : total x ≤ 1) (S : Bundle (Fin 4)) (hS : parity S = 1) :
    productLaw x (allOn : Bundle (Fin 4)) ≤ productLaw x S := by
  have H : x 0+x 1+x 2+x 3 ≤ 1 := by simpa [total,Fin.sum_univ_four] using hs
  let a := x 0; let b := x 1; let c := x 2; let d := x 3
  change a+b+c+d ≤ 1 at H
  have ha : 0≤a := (hx 0).1
  have hb : 0≤b := (hx 1).1
  have hc : 0≤c := (hx 2).1
  have hd : 0≤d := (hx 3).1
  have haa : 0≤1-a := sub_nonneg.mpr (hx 0).2
  have hbb : 0≤1-b := sub_nonneg.mpr (hx 1).2
  have hcc : 0≤1-c := sub_nonneg.mpr (hx 2).2
  have hdd : 0≤1-d := sub_nonneg.mpr (hx 3).2
  have ab : a*b ≤ (1-a)*(1-b) := pair_le_complements (by linarith only [H,hc,hd])
  have ac : a*c ≤ (1-a)*(1-c) := pair_le_complements (by linarith only [H,hb,hd])
  have ad : a*d ≤ (1-a)*(1-d) := pair_le_complements (by linarith only [H,hb,hc])
  have bc : b*c ≤ (1-b)*(1-c) := pair_le_complements (by linarith only [H,ha,hd])
  have bd : b*d ≤ (1-b)*(1-d) := pair_le_complements (by linarith only [H,ha,hc])
  have cd : c*d ≤ (1-c)*(1-d) := pair_le_complements (by linarith only [H,ha,hb])
  have h0 := mul_le_mul ab cd (mul_nonneg hc hd) (mul_nonneg haa hbb)
  have h01 := mul_le_mul_of_nonneg_left ab (mul_nonneg hc hd)
  have h02 := mul_le_mul_of_nonneg_left ac (mul_nonneg hb hd)
  have h03 := mul_le_mul_of_nonneg_left ad (mul_nonneg hb hc)
  have h12 := mul_le_mul_of_nonneg_left bc (mul_nonneg ha hd)
  have h13 := mul_le_mul_of_nonneg_left bd (mul_nonneg ha hc)
  have h23 := mul_le_mul_of_nonneg_left cd (mul_nonneg ha hb)
  simp only [parity, Fin.prod_univ_four, sign] at hS
  simp only [productLaw, Fin.prod_univ_four, weight, allOn, if_true]
  change a*b*c*d ≤
    (if S 0 then a else 1-a)*(if S 1 then b else 1-b)*
    (if S 2 then c else 1-c)*(if S 3 then d else 1-d)
  cases e0 : S 0 <;> cases e1 : S 1 <;> cases e2 : S 2 <;> cases e3 : S 3 <;>
    norm_num [e0,e1,e2,e3] at hS ⊢ <;>
    first | linarith only [h0] | linarith only [h01] | linarith only [h02] |
      linarith only [h03] | linarith only [h12] | linarith only [h13] | linarith only [h23]

theorem full_at_allOn_shift (x : Fin 4 → ℝ) (hx : ∀ i,0≤x i ∧ x i≤1)
    (hs : total x≤1) :
    ∃ q, IsAlmostIndependent x q ∧
      expect q (hit Finset.univ) =
        1-(1-x 0)*(1-x 1)*(1-x 2)*(1-x 3)+x 0*x 1*x 2*x 3 ∧
      ∀ p, IsAlmostIndependent x p → ∀ A,
        expect p (hit A)≤expect q (hit A) := by
  obtain ⟨T,q,ht,htmin,hq,hqi,hmax⟩ :=
    attaining_shift x hx (show 1<Fintype.card (Fin 4) by simp)
  refine ⟨q,hqi,?_ ,hmax⟩
  have t1 : parity (allOn : Bundle (Fin 4)) = 1 := by
    norm_num [parity, sign, allOn, Fin.prod_univ_four]
  have e : productLaw x T = productLaw x (allOn : Bundle (Fin 4)) :=
    le_antisymm (htmin _ t1) (four_allOn_min_even x hx hs T ht)
  rw [expect_full_hit q hqi.1.mass, hq]
  unfold ParityShift
  rw [e]
  simp only [parity_noneOn, mul_one, productLaw, Fin.prod_univ_four,
    weight, noneOn, allOn, if_true, Bool.false_eq_true, if_false]
  ring

end

#print axioms four_allOn_min_even
#print axioms full_at_allOn_shift

end MathProofs.CorrelationGapAlmostIndependent
