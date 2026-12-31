import Mathlib.Tactic
namespace DecisionStoppingGeneralPayoff
noncomputable section
open Finset
variable {S A:Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]

/-- Statewise regret bounded by one with an oracle action for each state. -/
theorem finite_posterior_regret (p:S→ℝ) (loss:S→A→ℝ)
    (P:∀ s,0  ≤  p s) (T:∑ s,p s=1)
    (L:∀ s a,0  ≤  loss s a ∧ loss s a  ≤  1)
    (Oracle:∀ s,∃ a,loss s a=0):
    ∃ a:A,(∑ s,p s*loss s a)  ≤  1-1/(Fintype.card S:ℝ):=by
  classical
  have C:0<(Fintype.card S:ℝ):=by exact_mod_cast Fintype.card_pos
  have E:(∑ _s:S,1/(Fintype.card S:ℝ))=∑ s,p s:=by
    rw [T,sum_const,card_univ,nsmul_eq_mul]
    field_simp
  obtain ⟨j,_,HJ⟩:=exists_le_of_sum_le (univ_nonempty) E.le
  obtain ⟨a,HA⟩:=Oracle j
  refine ⟨a,?_⟩
  have U:(∑ s,p s*loss s a)  ≤  ∑ s,if s=j then 0 else p s:=by
    apply sum_le_sum;intro s hs
    split_ifs with H
    · rw [H,HA,mul_zero]
    · exact (mul_le_mul_of_nonneg_left (L s a).2 (P s)).trans_eq (mul_one _)
  have V:(∑ s,if s=j then 0 else p s)=1-p j:=by
    have E:(∑ s,if s=j then 0 else p s)=(∑ s,p s)-(∑ s,if s=j then p s else 0):=by
      rw [←sum_sub_distrib]
      apply sum_congr rfl
      intro s _
      split_ifs <;> simp
    rw [E,T]
    simp
  rw [V] at U
  linarith

theorem posterior_normalized_menu (p:S→ℝ) (loss:S→A→ℝ)
    (P:∀ s,0  ≤  p s) (T:∑ s,p s=1)
    (L:∀ s a,0  ≤  loss s a ∧ loss s a  ≤  1)
    (Oracle:∀ s,∃ a,loss s a=0) (HC:2 ≤ Fintype.card S):
    let cap:ℝ:=1-1/(Fintype.card S:ℝ)
    (∀ s a,|1-loss s a/cap| ≤ 1) ∧
    (∀ a,(∑ s,p s*(1-loss s a/cap)) ≤ 1) ∧
    (∃ a,0 ≤ ∑ s,p s*(1-loss s a/cap)):=by
  let cap:ℝ:=1-1/(Fintype.card S:ℝ)
  have HC':(2:ℝ) ≤ Fintype.card S:=by exact_mod_cast HC
  have CP:0<(Fintype.card S:ℝ):=by linarith
  have H:1/(Fintype.card S:ℝ) ≤ 1/2:=by
    apply (div_le_iff₀ CP).2
    linarith
  have capP:0<cap:=by dsimp [cap];linarith
  have capH:1/2 ≤ cap:=by dsimp [cap];linarith
  refine ⟨?_,?_,?_⟩
  · intro s a
    have U:loss s a/cap ≤ 2:=(div_le_iff₀ capP).2 (by linarith [(L s a).2])
    exact abs_le.mpr ⟨by linarith,by linarith [div_nonneg (L s a).1 capP.le]⟩
  · intro a
    calc
      (∑ s,p s*(1-loss s a/cap))  ≤  ∑ s,p s:=by
        apply sum_le_sum;intro s _
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1-loss s a/cap ≤ 1 by linarith [div_nonneg (L s a).1 capP.le]) (P s)
      _=1:=T
  · obtain ⟨a,H⟩:=finite_posterior_regret p loss P T L Oracle
    refine ⟨a,?_⟩
    have A:(∑ s,p s*(1-loss s a/cap))=1-(∑ s,p s*loss s a)/cap:=by
      simp_rw [mul_sub,mul_one,←mul_div_assoc,sum_sub_distrib,←sum_div,T]
    rw [A]
    exact sub_nonneg.mpr ((div_le_iff₀ capP).2 (by simpa [cap] using H))

#print axioms finite_posterior_regret
#print axioms posterior_normalized_menu
end
end DecisionStoppingGeneralPayoff
