import MathProofs.OrderValueBoxPolicy

namespace OrderValue
open scoped BigOperators
open Finset
noncomputable section

def scaleLaw {n : ℕ} (s : ℝ) (hs : 0≤s) (X : Law n) : Law n where
  x i := s*X.x i
  p := X.p
  xp i := mul_nonneg hs (X.xp i)
  pp := X.pp
  mass := X.mass

theorem mu_scale {n : ℕ} (X : Law n) (s : ℝ) (hs : 0≤s) :
    mu (scaleLaw s hs X) = s*mu X := by
  simp only [mu,scaleLaw,mul_left_comm,←mul_sum]

theorem stop_scale {n : ℕ} (X : Law n) (s t : ℝ) (hs : 0≤s) :
    stop (scaleLaw s hs X) (s*t) = s*stop X t := by
  simp only [stop,scaleLaw,←mul_max_of_nonneg _ _ hs,mul_left_comm,←mul_sum]

theorem after_scale {n m : ℕ} (X : Law n) (Y : Law m) (s : ℝ) (hs : 0≤s) :
    after (scaleLaw s hs X) (scaleLaw s hs Y)=s*after X Y := by
  unfold after
  rw [mu_scale,stop_scale]

theorem avg_scale {n m : ℕ} (X : Law n) (Y : Law m) (s : ℝ) (hs : 0≤s) :
    averageAfter (scaleLaw s hs X) (scaleLaw s hs Y)=s*averageAfter X Y := by
  unfold averageAfter
  rw [after_scale,after_scale]
  ring

theorem h3_scale {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k) (s : ℝ) (hs : 0≤s) :
    H3 (scaleLaw s hs X) (scaleLaw s hs Y) (scaleLaw s hs Z)=s*H3 X Y Z := by
  simp only [H3,avg_scale,stop_scale]
  ring

theorem r3_scale {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k) (s : ℝ) (hs : 0≤s) :
    R3 (scaleLaw s hs X) (scaleLaw s hs Y) (scaleLaw s hs Z)=s*R3 X Y Z := by
  simp only [R3,after_scale,stop_scale]
  ring

theorem hr3_swap {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k) :
    (H3 X Y Z=H3 Y X Z ∧ R3 X Y Z=R3 Y X Z) ∧
    (H3 X Y Z=H3 X Z Y ∧ R3 X Y Z=R3 X Z Y) := by
  simp only [H3,R3,averageAfter]
  constructor
  · constructor
    · rw [add_comm (after X Y) (after Y X)]
      ring
    · ring
  · constructor
    · rw [add_comm (after Y Z) (after Z Y)]
      ring
    · ring

theorem h3_nonneg {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k) : 0≤H3 X Y Z := by
  have Q {a : ℕ} (W : Law a) (t : ℝ) := (mu_nonneg W).trans (stop_ge_mu W t)
  unfold H3
  linarith only [Q X (averageAfter Y Z), Q Y (averageAfter Z X), Q Z (averageAfter X Y)]

theorem after_le_μsum {n m : ℕ} (X : Law n) (Y : Law m) : after X Y≤mu X+mu Y :=
  stop_le_mean_plus X (mu Y) (mu_nonneg Y)

theorem r3_le_μsum {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k) :
    R3 X Y Z ≤ mu X+mu Y+mu Z := by
  have Q {a b c : ℕ} (A : Law a) (B : Law b) (C : Law c) :
      stop A (after B C)≤mu A+(mu B+mu C) := by
    exact (stop_mono A (after_le_μsum B C)).trans
      (stop_le_mean_plus A _ (add_nonneg (mu_nonneg B) (mu_nonneg C)))
  unfold R3
  linarith only [Q X Y Z, Q X Z Y, Q Y Z X, Q Y X Z, Q Z X Y, Q Z Y X]

theorem ordered_box_policy {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k)
    (hab : mu X≤mu Y) (hbc : mu Y≤mu Z) (cover : CoversUnit) :
    (47/50 : ℝ)*R3 X Y Z ≤ H3 X Y Z := by
  rcases eq_or_lt_of_le (mu_nonneg Z) with h | h
  · have R := r3_le_μsum X Y Z
    have H := h3_nonneg X Y Z
    linarith only [R,H,hab,hbc,h]
  · let s := (mu Z)⁻¹
    have hs : 0<s := inv_pos.mpr h
    have N : mu (scaleLaw s hs.le Z)=1 := by
      rw [mu_scale]
      exact inv_mul_cancel₀ h.ne'
    have U := ordered_normalized_box_policy (scaleLaw s hs.le X) (scaleLaw s hs.le Y)
      (scaleLaw s hs.le Z) (by simp only [mu_scale]; gcongr)
      (by simp only [mu_scale]; gcongr) N cover
    rw [r3_scale,h3_scale] at U
    apply le_of_mul_le_mul_left _ hs
    linarith only [U]

theorem all_box_policy {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k)
    (cover : CoversUnit) : (47/50 : ℝ)*value (revealedThreeTree X Y Z) ≤
      value (hiddenThreeTree X Y Z) := by
  rw [revealedThree_value,hiddenThree_value]
  have swap₁ := (hr3_swap X Y Z).1
  have swap₂ := (hr3_swap X Y Z).2
  rcases le_total (mu X) (mu Y) with xy | yx
  · rcases le_total (mu Y) (mu Z) with yz | zy
    · exact ordered_box_policy X Y Z xy yz cover
    · rcases le_total (mu X) (mu Z) with xz | zx
      · rw [swap₂.1,swap₂.2]; exact ordered_box_policy X Z Y xz zy cover
      · rw [swap₂.1,swap₂.2, (hr3_swap X Z Y).1.1, (hr3_swap X Z Y).1.2]
        exact ordered_box_policy Z X Y zx xy cover
  · rcases le_total (mu X) (mu Z) with xz | zx
    · rw [swap₁.1,swap₁.2]; exact ordered_box_policy Y X Z yx xz cover
    · rcases le_total (mu Y) (mu Z) with yz | zy
      · rw [swap₁.1,swap₁.2,(hr3_swap Y X Z).2.1,(hr3_swap Y X Z).2.2]
        exact ordered_box_policy Y Z X yz zx cover
      · rw [swap₁.1,swap₁.2,(hr3_swap Y X Z).2.1,(hr3_swap Y X Z).2.2,
          (hr3_swap Y Z X).1.1,(hr3_swap Y Z X).1.2]
        exact ordered_box_policy Z Y X zy yx cover

#print axioms mu_scale
#print axioms stop_scale
#print axioms ordered_box_policy
#print axioms all_box_policy
end
end OrderValue
