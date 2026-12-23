import MathProofs.OrderValueBound

namespace OrderValue
open scoped BigOperators
open Finset
noncomputable section

theorem min_shift (c a b : ℝ) (hb : 0≤b) : min c a-b≤min c (a-b) := by
  apply le_min
  · linarith only [min_le_left c a,hb]
  · exact sub_le_sub_right (min_le_right c a) _

theorem spike_family_formulas (m : ℕ) (t p : ℝ) (ht : 0≤t) (h1 : t<1)
    (hp : 0<p) (hp1 : p≤1/2) (hpt : p≤1-t) :
    let X := spike p hp (hp1.trans (by norm_num))
    let H := hiddenFamily X 1 (1+t) m
    let R := revealedFamily X 1 (1+t) m
    R=affine m t-p*((1+t)/2+(m:ℝ)/(2*((m+2:ℕ):ℝ))) ∧
    R-H=(∑ r∈range (m+1),min t ((r:ℝ)*(1-t-p)))/denominator m := by
  let X := spike p hp (hp1.trans (by norm_num))
  let b := 1+t
  have Hμ : mu X=1 := spike_mean _ _ _
  have hpb : b≤1/p := by
    apply (le_div_iff₀ hp).mpr
    have H := mul_le_mul (show b≤2 by dsimp [b]; linarith) hp1 hp.le (by norm_num : (0:ℝ)≤2)
    linarith
  have E₁ : yLow X 1=1 := by simp [yLow,Hμ]
  have E₂ : yHigh X 1=2-p := by
    have H := spike_stop p hp (hp1.trans (by norm_num)) 1 (by norm_num) ((le_add_of_nonneg_right ht).trans hpb)
    change stop X 1=1+(1-p)*1 at H
    unfold yHigh
    linarith only [H]
  have E₃ : stop X b=1+(1-p)*b := spike_stop p hp (hp1.trans (by norm_num)) b (by dsimp [b]; linarith) hpb
  have hA : yLow X 1≤b := by rw [E₁]; dsimp [b]; linarith
  have hB : b≤yHigh X 1 := by rw [E₂]; dsimp [b]; linarith
  constructor
  · change revealedFamily X 1 b m=_
    rw [family_revealed_central X 1 b m hA hB,E₂,E₃]
    unfold b affine
    have hm : ((m+2:ℕ):ℝ)≠0 := by positivity
    field_simp [hm]
    <;> push_cast <;> ring
  · change revealedFamily X 1 b m-hiddenFamily X 1 b m=_
    rw [family_gap X 1 b m hA hB,E₁,E₂]
    congr 1
    apply sum_congr rfl
    intro i hi
    dsimp [b]
    rw [add_sub_cancel_left]
    congr 2
    ring

theorem spike_family_near (m j : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃ X : Law 2, ∃ b : ℝ, 1≤b ∧ 0<revealedFamily X 1 b m ∧
      hiddenFamily X 1 b m < (1-loss m j+ε)*revealedFamily X 1 b m := by
  let t := cut j
  have ht : 0≤t := cut_ge _
  have h1 : t<1 := cut_lt _
  let p := min ε ((1-t)/2)
  have hp : 0<p := lt_min hε (by linarith)
  have hpε : p≤ε := min_le_left _ _
  have hpB : p≤(1-t)/2 := min_le_right _ _
  have hp1 : p≤1/2 := by linarith
  have hpT : p≤1-t := by linarith
  let X := spike p hp (hp1.trans (by norm_num))
  let b := 1+t
  let R := revealedFamily X 1 b m
  let H := hiddenFamily X 1 b m
  let W := affine m t
  let N := denominator m
  have hb : 1≤b := by dsimp [b]; linarith
  have Rpos : 0<R := by
    have G : 0<stop X b := (by linarith : 0<b).trans_le (stop_ge_level X b)
    have Q : 0≤∑ r∈range (m+1),revealTerm X 1 b r := by
      apply sum_nonneg
      intro r _
      by_cases T:r=0
      · rw [revealTerm,if_pos T]
        exact (show 0≤b by linarith).trans (le_max_left _ _)
      · rw [revealTerm,if_neg T]
        exact add_nonneg ((show 0≤b by linarith).trans (le_max_left b (yLow X 1)))
          (mul_nonneg (by positivity) ((show 0≤b by linarith).trans (le_max_left b (yHigh X 1))))
    exact add_pos_of_pos_of_nonneg (div_pos G (by norm_num)) (div_nonneg Q (denom_pos _).le)
  have ⟨Rform,Jform⟩ := spike_family_formulas m t p ht h1 hp hp1 hpT
  change R=W-p*((1+t)/2+(m:ℝ)/(2*((m+2:ℕ):ℝ))) at Rform
  change R-H=(∑ r∈range (m+1),min t ((r:ℝ)*(1-t-p)))/N at Jform
  have RW : R≤W := by
    rw [Rform]
    exact sub_le_self _ (by positivity)
  have W1 : 1≤W := by
    have A : 0≤((m:ℝ)+1)/((m+2:ℕ):ℝ) := by positivity
    have B : 0≤t/((m+2:ℕ):ℝ) := by positivity
    unfold W affine
    linarith
  have hB : shape m t/N=loss m j*W := by
    change shape m t/N=(shape m t/(N*W))*W
    have HN : N≠0 := (denom_pos m).ne'
    have HW : W≠0 := (affine_pos m t ht).ne'
    field_simp [HN,HW] <;> ring
  have gap : loss m j*W-p/2≤R-H := by
    rw [←hB,Jform]
    have G : shape m t-(∑ r∈range (m+1),(r:ℝ)*p)≤∑ r∈range (m+1),min t ((r:ℝ)*(1-t-p)) := by
      unfold shape
      rw [←sum_sub_distrib]
      apply sum_le_sum
      intro r _
      rw [show (r:ℝ)*(1-t-p)=(r:ℝ)*(1-t)-(r:ℝ)*p by ring]
      exact min_shift _ _ _ (by positivity)
    have T : (∑ r∈range (m+1),(r:ℝ)*p)/N≤p/2 := by
      unfold N denominator
      rw [←sum_mul,sum_naturals]
      apply (div_le_iff₀ (by positivity)).mpr
      push_cast
      have E : 0≤p*((m:ℝ)+1) := by positivity
      nlinarith only [E]
    have J := div_le_div_of_nonneg_right G (denom_pos m).le
    rw [sub_div] at J
    linarith only [T,J]
  refine ⟨X,b,hb,Rpos,?_⟩
  change H<(1-loss m j+ε)*R
  by_cases B : 0≤loss m j-ε
  · have hE : p/2<ε*W := by
      have P := mul_pos hε (show 0<W-1/2 by linarith only [W1])
      nlinarith only [P,hpε]
    have T := mul_le_mul_of_nonneg_left RW B
    nlinarith only [T,hE,gap]
  · have B' : 0<ε-loss m j := by linarith
    have P := mul_pos B' Rpos
    have nn : 0≤R-H := by
      rw [Jform]
      exact div_nonneg (sum_nonneg fun r _=>le_min ht
        (mul_nonneg (by positivity) (by linarith only [hpT]))) (denom_pos _).le
    nlinarith only [P,nn]

theorem sharp_repeated_sure_family (m : ℕ) :
    ∃ j≤m,
      (∀ i≤m,loss m i≤loss m j) ∧
      (∀ {n : ℕ} (X : Law n) (a b : ℝ),0≤a → a≤b →
        (1-loss m j)*revealedFamily X a b m≤hiddenFamily X a b m) ∧
      (∀ ε : ℝ,0<ε → ∃ X : Law 2,∃ b : ℝ,1≤b ∧ 0<revealedFamily X 1 b m ∧
        hiddenFamily X 1 b m<(1-loss m j+ε)*revealedFamily X 1 b m) := by
  classical
  have hne : (range (m+1)).Nonempty := ⟨0,mem_range.mpr (Nat.zero_lt_succ _)⟩
  obtain ⟨j,hj,hjMax⟩ := exists_max_image (range (m+1)) (loss m) hne
  have hj' : j≤m := by have := mem_range.mp hj; omega
  have hm : ∀ i≤m,loss m i≤loss m j := by intro i hi; exact hjMax i (mem_range.mpr (by omega))
  exact ⟨j,hj',hm,fun X a b ha hab=>family_bound m j hj' hm X a b ha hab,
    fun ε hε=>spike_family_near m j ε hε⟩

#print axioms spike_family_near
#print axioms sharp_repeated_sure_family
end
end OrderValue
