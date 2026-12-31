import MathProofs.DecisionCapacityRelaxationGap
namespace DecisionCapacity
open Finset DecisionChannelCoverage
noncomputable section

theorem cyc_cover_price_count {m : ℕ} (d:Fin (m+1)→ZMod 12) :
    2*coverCount (groupSupport cyclicNoise) d≤ 3*(m+1+3) := by
  rw [cyclic_count_image]
  have C : (univ.image d).card≤ m+1 := by
    have H:=card_image_le (s:=univ) (f:=d)
    simpa using H
  by_cases H : m+1≤ 3
  · have V:=cyclic_union_le (univ.image d)
    omega
  · by_cases E : m+1=4
    · have V:=cyclic_four_upper (univ.image d) (by omega)
      omega
    · have V : (cyclicUnion (univ.image d)).card≤ 12:=(card_le_univ _).trans (by rw [ZMod.card])
      omega

theorem cyc_uniform_price_bound {m : ℕ} (δ : ℝ) (D : 0≤δ) (d : Fin (m+1)→ZMod 12) :
    bookValue (cycW δ) uniformPrior d ≤ cycRelaxed δ+(δ/8)*((m:ℝ)+1-4) := by
  unfold cycW cycNoise cycRelaxed cycValue
  rw [levelNoise_book cyclicNoise ((1-3*δ)/12) δ D,ZMod.card]
  have H : 2*(coverCount (groupSupport cyclicNoise) d:ℝ)≤ 3*((m:ℝ)+1+3) := by
    exact_mod_cast cyc_cover_price_count d
  have K := mul_le_mul_of_nonneg_left H D
  push_cast
  nlinarith only [K]

theorem cyc_expected_budget_upper (N : ℕ) [Nonempty (Fin N)] (δ R : ℝ) (D : 0≤δ)
    (H : AlphabetPass N (cycW δ) 4 R) :
    R≤ cycRelaxed δ := by
  obtain ⟨_,V⟩:=(expected_alphabet_price N (cycW δ) 4 R).1 H
  obtain ⟨m,d,hd⟩:=V uniformPrior uniformPrior_ok (δ/8) (by positivity)
  have T := cyc_uniform_price_bound δ D d
  push_cast at T
  linarith only [hd,T]

theorem cyc_expected_budget_exact (δ : ℝ) (D : 0≤δ) :
    AlphabetPass 5 (cycW δ) 4 (cycRelaxed δ) ∧
    ∀ R, AlphabetPass 5 (cycW δ) 4 R→R≤ cycRelaxed δ :=
  ⟨cyc_expected_budget_lower δ D,fun R=>cyc_expected_budget_upper 5 δ R D⟩

#print axioms cyc_cover_price_count
#print axioms cyc_uniform_price_bound
#print axioms cyc_expected_budget_exact
end
end DecisionCapacity
