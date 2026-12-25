import MathProofs.OrderValueActiveSecondOrder.ThirdOrderUntruncatedBudget
import MathProofs.OrderValueActiveSecondOrder.ThirdOrderRareSpikes
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1500000
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

/-- Undo the active deficit and price normalization exactly. -/
theorem active_untruncated_price_identity (hne:U.Nonempty):
    let d:=xAvg F B c U
    let J:=average (fun i=>max 0 ((c i:ℝ)-F 0)) U
    B=d+F 0+J ∧
    base F B-5/2*d=3/2*(F 0-d)+J-stageDefect F B/2:=by
  dsimp only
  let d:=xAvg F B c U
  let J:=average (fun i=>max 0 ((c i:ℝ)-F 0)) U
  have E:(∑ i∈U,deficit F B (c i))=
      (U.card:ℝ)*(B-F 0)-∑ i∈U,max 0 ((c i:ℝ)-F 0):=by
    have H:(∑ _i∈U,(B-F 0))=(U.card:ℝ)*(B-F 0):=by rw [sum_const,nsmul_eq_mul]
    rw [←H,←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    unfold deficit
    rcases le_total (c i:ℝ) (F 0) with H|H
    · rw [max_eq_right H,max_eq_left (sub_nonpos.mpr H)];ring
    · rw [max_eq_left H,max_eq_right (sub_nonneg.mpr H)];ring
  have Mp:0<(U.card:ℝ):=by exact_mod_cast card_pos.mpr hne
  have I:B=d+F 0+J:=by
    dsimp [d,J,xAvg,average]
    rw [E]
    field_simp [Mp.ne']
    ring
  refine ⟨I,?_⟩
  unfold base stageDefect
  linarith only [I]

theorem untruncated_surplus_ge_high (hF:StageShape F)(hne:U.Nonempty)
    (lip:∀ a b:ℝ,a≤b→F b≤F a+(b-a)):
    average (fun i=>max 0 (surplus F B (c i)-max 0 (F (F 0)-B))) U≤
    average (fun i=>max 0 ((c i:ℝ)-F 0)) U:=by
  unfold average
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro i hi
  apply max_le (le_max_left _ _)
  by_cases H:(c i:ℝ)≤F 0
  · have L:=hF.mono H
    have Q:F (F 0)-B≤max 0 (F (F 0)-B):=le_max_right _ _
    unfold surplus
    linarith only [L,Q,le_max_left 0 ((c i:ℝ)-F 0)]
  · have L:=lip (F 0) (c i:ℝ) (le_of_not_ge H)
    have Q:F (F 0)-B≤max 0 (F (F 0)-B):=le_max_right _ _
    unfold surplus
    linarith only [L,Q,le_max_right 0 ((c i:ℝ)-F 0)]

theorem active_sure_lower_from_untruncated (hF:StageShape F)(hne:U.Nonempty)
    (act:∀ i∈U,B≤F (c i)):
    ∀ i∈U,xAvg F B c U+average (fun i=>max 0 ((c i:ℝ)-F 0)) U≤(c i:ℝ):=by
  intro i hi
  have E: B=xAvg F B c U+F 0+average (fun i=>max 0 ((c i:ℝ)-F 0)) U:=(active_untruncated_price_identity (F:=F) (c:=c) (B:=B) hne).1
  have H:=hF.upper (c i:ℝ) (NNReal.coe_nonneg _)
  linarith only [E,H,act i hi]

#print axioms active_untruncated_price_identity
#print axioms untruncated_surplus_ge_high
#print axioms active_sure_lower_from_untruncated
end
end HeterogeneousSure
end OrderValue
