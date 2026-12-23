import MathProofs.OrderValueEqualMeansCertifiedCore

namespace OrderValue
noncomputable section

theorem equal_frontier_ratio_upper (r : ℝ) (hr : (26+8*Real.sqrt 34)/75<r) :
    ∃ A : Law 1, ∃ B : Law 2, ∃ C : Law 3,
      mu A=1 ∧ mu B=1 ∧ mu C=1 ∧
      0<rF (stop A) (stop B) (stop C) ∧
      hF (stop A) (stop B) (stop C)<r*rF (stop A) (stop B) (stop C) := by
  let L := 4*equalFrontierLambda
  let ρ := (26+8*Real.sqrt 34)/75
  have L0 : 0<L := by dsimp [L]; linarith [equalFrontier_lambda_range.1]
  have M : L/(L+1)=ρ := equal_frontier_retention_constant
  have ρ1 : ρ<1 := by rw [←M]; exact (div_lt_iff₀ (by linarith)).2 (by linarith)
  let q := min r ((ρ+1)/2)
  have hq : ρ<q := lt_min hr (by linarith)
  have q1 : q<1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let K := q/(1-q)
  have K1 : L<K := by
    apply (lt_div_iff₀ (sub_pos.mpr q1)).2
    have H := (div_lt_iff₀ (by linarith : 0<L+1)).1 (M ▸ hq : L/(L+1)<q)
    linarith
  have K0 : 0<K := L0.trans K1
  have Eq : K/(K+1)=q := by
    dsimp [K]
    have n : 1-q ≠ 0 := by linarith
    field_simp [n]
    <;> ring
  obtain ⟨A,B,C,ma,mb,mc,e⟩ := equal_frontier_upper_sharp K1
  have E {n : ℕ} (X : Law n) (μ : mu X=1) (s : ℝ) : 1≤stop X s := μ ▸ stop_ge_mu X s
  have Rpos : 0<rF (stop A) (stop B) (stop C) := by
    unfold rF
    linarith only [E A ma (pairF (stop B) (stop C)),E A ma (pairF (stop C) (stop B)),
      E B mb (pairF (stop C) (stop A)),E B mb (pairF (stop A) (stop C)),
      E C mc (pairF (stop A) (stop B)),E C mc (pairF (stop B) (stop A))]
  refine ⟨A,B,C,ma,mb,mc,Rpos,?_⟩
  have qq : q≤r := min_le_left _ _
  apply lt_of_lt_of_le (b:=q*rF (stop A) (stop B) (stop C)) _ (mul_le_mul_of_nonneg_right qq Rpos.le)
  rw [←Eq,div_mul_eq_mul_div]
  apply (lt_div_iff₀ (by linarith : 0<K+1)).2
  simpa only [mul_comm (hF (stop A) (stop B) (stop C)) (K+1)] using e

#print axioms equal_frontier_ratio_upper
end
end OrderValue
