import MathProofs.OrderValueTighterPolicy
import MathProofs.OrderValueScale
namespace OrderValue
noncomputable section
theorem ordered_tighter_policy {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k)
    (hab : mu X≤mu Y) (hbc : mu Y≤mu Z) {N M : ℤ} (hN : 0<N) (hM : 0≤M) (cover : CoversTighter N M) :
    (4*(N:ℝ)/(4*(N:ℝ)+(M:ℝ)))*R3 X Y Z ≤ H3 X Y Z := by
  rcases eq_or_lt_of_le (mu_nonneg Z) with h | h
  · have R := r3_le_μsum X Y Z
    have H := h3_nonneg X Y Z
    have R0 : R3 X Y Z ≤ 0 := by linarith only [R,hab,hbc,h]
    have n0 : (0:ℝ)≤(N:ℝ) := by exact_mod_cast hN.le
    have m0 : (0:ℝ)≤(M:ℝ) := by exact_mod_cast hM
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) R0).trans H
  · let s := (mu Z)⁻¹
    have hs : 0<s := inv_pos.mpr h
    have N : mu (scaleLaw s hs.le Z)=1 := by
      rw [mu_scale]
      exact inv_mul_cancel₀ h.ne'
    have U := ordered_normalized_tighter_policy (scaleLaw s hs.le X) (scaleLaw s hs.le Y)
      (scaleLaw s hs.le Z) (by simp only [mu_scale]; gcongr)
      (by simp only [mu_scale]; gcongr) N hN hM cover
    rw [r3_scale,h3_scale] at U
    apply le_of_mul_le_mul_left _ hs
    linarith only [U]

theorem all_tighter_policy {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k)
    {N M : ℤ} (hN : 0<N) (hM : 0≤M) (cover : CoversTighter N M) : (4*(N:ℝ)/(4*(N:ℝ)+(M:ℝ)))*value (revealedThreeTree X Y Z) ≤
      value (hiddenThreeTree X Y Z) := by
  rw [revealedThree_value,hiddenThree_value]
  have swap₁ := (hr3_swap X Y Z).1
  have swap₂ := (hr3_swap X Y Z).2
  rcases le_total (mu X) (mu Y) with xy | yx
  · rcases le_total (mu Y) (mu Z) with yz | zy
    · exact ordered_tighter_policy X Y Z xy yz hN hM cover
    · rcases le_total (mu X) (mu Z) with xz | zx
      · rw [swap₂.1,swap₂.2]; exact ordered_tighter_policy X Z Y xz zy hN hM cover
      · rw [swap₂.1,swap₂.2, (hr3_swap X Z Y).1.1, (hr3_swap X Z Y).1.2]
        exact ordered_tighter_policy Z X Y zx xy hN hM cover
  · rcases le_total (mu X) (mu Z) with xz | zx
    · rw [swap₁.1,swap₁.2]; exact ordered_tighter_policy Y X Z yx xz hN hM cover
    · rcases le_total (mu Y) (mu Z) with yz | zy
      · rw [swap₁.1,swap₁.2,(hr3_swap Y X Z).2.1,(hr3_swap Y X Z).2.2]
        exact ordered_tighter_policy Y Z X yz zx hN hM cover
      · rw [swap₁.1,swap₁.2,(hr3_swap Y X Z).2.1,(hr3_swap Y X Z).2.2,
          (hr3_swap Y Z X).1.1,(hr3_swap Y Z X).1.2]
        exact ordered_tighter_policy Z Y X zy yx hN hM cover

#print axioms mu_scale
#print axioms stop_scale
#print axioms ordered_tighter_policy
#print axioms all_tighter_policy
end
end OrderValue
