import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! Real-variable alternative to normal-family arguments for strict curvature.
A forward divided difference equals a local second derivative exactly. -/
open Set
namespace MathProofs.SequentialRobustLearning

noncomputable def forwardSecond (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (f (x+2*h) - 2*f (x+h) + f x)/h^2

theorem forwardSecond_witness {f f₁ f₂ : ℝ → ℝ} {x h : ℝ} (hh : 0 < h)
    (h₁ : ∀ t ∈ Icc x (x+2*h), HasDerivAt f (f₁ t) t)
    (h₂ : ∀ t ∈ Icc x (x+2*h), HasDerivAt f₁ (f₂ t) t) :
    ∃ y ∈ Ioo x (x+2*h), f₂ y = forwardSecond f x h := by
  let c := forwardSecond f x h
  let g := fun t ↦ f t - (c/2)*(t-x)^2
  let d := fun t ↦ f₁ t - c*(t-x)
  have hg (t : ℝ) (ht : t ∈ Icc x (x+2*h)) : HasDerivAt g (d t) t := by
    have hp := (((hasDerivAt_id t).sub_const x).pow 2).const_mul (c/2)
    convert (h₁ t ht).sub hp using 1
    simp [d]
    ring
  have hd (t : ℝ) (ht : t ∈ Icc x (x+2*h)) : HasDerivAt d (f₂ t - c) t := by
    convert (h₂ t ht).sub (((hasDerivAt_id t).sub_const x).const_mul c) using 1 <;>
      simp [d]
  have hxa : x < x+h := by linarith only [hh]
  have hxb : x+h < x+2*h := by linarith only [hh]
  have hGL : ContinuousOn g (Icc x (x+h)) := by
    intro t ht
    exact (hg t ⟨ht.1,ht.2.trans hxb.le⟩).continuousAt.continuousWithinAt
  have hGR : ContinuousOn g (Icc (x+h) (x+2*h)) := by
    intro t ht
    exact (hg t ⟨hxa.le.trans ht.1,ht.2⟩).continuousAt.continuousWithinAt
  obtain ⟨u,hu,hU⟩ := exists_hasDerivAt_eq_slope g d hxa hGL
    (fun t ht ↦ hg t ⟨ht.1.le,ht.2.le.trans hxb.le⟩)
  obtain ⟨v,hv,hV⟩ := exists_hasDerivAt_eq_slope g d hxb hGR
    (fun t ht ↦ hg t ⟨hxa.le.trans ht.1.le,ht.2.le⟩)
  have hG : g (x+2*h)-g (x+h) = g (x+h)-g x := by
    dsimp [g,c,forwardSecond]
    field_simp [hh.ne']
    ring
  have hEq : d u = d v := by
    rw [hU,hV,hG]
    congr 1 <;> ring
  have huv := hu.2.trans hv.1
  have hcD : ContinuousOn d (Icc u v) := by
    intro t ht
    exact (hd t ⟨hu.1.le.trans ht.1,ht.2.trans hv.2.le⟩).continuousAt.continuousWithinAt
  obtain ⟨y,hy,hY⟩ := exists_hasDerivAt_eq_slope d (fun t ↦ f₂ t - c) huv hcD
    (fun t ht ↦ hd t ⟨hu.1.le.trans ht.1.le,ht.2.le.trans hv.2.le⟩)
  rw [hEq,sub_self,zero_div] at hY
  exact ⟨y,⟨hu.1.trans hy.1,hy.2.trans hv.2⟩,sub_eq_zero.mp hY⟩

theorem forwardSecond_perturbation {f g : ℝ → ℝ} {x h e : ℝ} (hh : 0 < h)
    (hE : ∀ t ∈ Icc x (x+2*h), |f t-g t| ≤ e) :
    |forwardSecond f x h - forwardSecond g x h| ≤ 4*e/h^2 := by
  have hx := hE x ⟨le_rfl,by linarith only [hh]⟩
  have hm := hE (x+h) ⟨by linarith only [hh],by linarith only [hh]⟩
  have hy := hE (x+2*h) ⟨by linarith only [hh],le_rfl⟩
  have hL := (abs_le.mp hx).1
  have hH := (abs_le.mp hx).2
  have hmL := (abs_le.mp hm).1
  have hmH := (abs_le.mp hm).2
  have hyL := (abs_le.mp hy).1
  have hyH := (abs_le.mp hy).2
  unfold forwardSecond
  rw [←sub_div,abs_div,abs_of_pos (sq_pos_of_pos hh)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg h)
  exact abs_le.mpr ⟨by linarith only [hL,hmH,hyL],by linarith only [hH,hmL,hyH]⟩

theorem negative_curvature_from_uniform_values {f f₁ f₂ g g₁ g₂ : ℝ → ℝ} {x h e m L : ℝ}
    (hh : 0 < h)
    (hf₁ : ∀ t ∈ Icc x (x+2*h), HasDerivAt f (f₁ t) t)
    (hf₂ : ∀ t ∈ Icc x (x+2*h), HasDerivAt f₁ (f₂ t) t)
    (hg₁ : ∀ t ∈ Icc x (x+2*h), HasDerivAt g (g₁ t) t)
    (hg₂ : ∀ t ∈ Icc x (x+2*h), HasDerivAt g₁ (g₂ t) t)
    (hG : ∀ t ∈ Icc x (x+2*h), g₂ t ≤ -m)
    (hL : ∀ t ∈ Icc x (x+2*h), |f₂ x-f₂ t| ≤ 2*h*L)
    (hE : ∀ t ∈ Icc x (x+2*h), |f t-g t| ≤ e)
    (hM : 4*e/h^2 + 2*h*L < m) :
    f₂ x < 0 := by
  obtain ⟨u,hu,hU⟩ := forwardSecond_witness hh hf₁ hf₂
  obtain ⟨v,hv,hV⟩ := forwardSecond_witness hh hg₁ hg₂
  have hD := (abs_le.mp (forwardSecond_perturbation hh hE)).2
  have hL' := (abs_le.mp (hL u ⟨hu.1.le,hu.2.le⟩)).2
  have hG' := hG v ⟨hv.1.le,hv.2.le⟩
  linarith only [hD,hL',hG',hU,hV,hM]


/-- A fixed uniform value tolerance implies strict curvature on a smaller
interval. The family only needs a bounded third derivative, not convergence
of any derivative or a complex normal-family theorem. -/
theorem uniform_negative_curvature_tolerance {l r R m L : ℝ}
    (hr : r < R) (hm : 0 < m) (hL : 0 ≤ L) :
    ∃ e > 0,
      ∀ {f f₁ f₂ f₃ g g₁ g₂ : ℝ → ℝ},
        (∀ t ∈ Icc l R, HasDerivAt f (f₁ t) t) →
        (∀ t ∈ Icc l R, HasDerivAt f₁ (f₂ t) t) →
        (∀ t ∈ Icc l R, HasDerivAt f₂ (f₃ t) t) →
        (∀ t ∈ Icc l R, |f₃ t| ≤ L) →
        (∀ t ∈ Icc l R, HasDerivAt g (g₁ t) t) →
        (∀ t ∈ Icc l R, HasDerivAt g₁ (g₂ t) t) →
        (∀ t ∈ Icc l R, g₂ t ≤ -m) →
        (∀ t ∈ Icc l R, |f t-g t| ≤ e) →
        ∀ x ∈ Icc l r, f₂ x < 0 := by
  let h := min ((R-r)/4) (m/(8*(L+1)))
  have hLp : 0 < 8*(L+1) := by linarith only [hL]
  have hh : 0 < h := lt_min (by linarith only [hr]) (div_pos hm hLp)
  let e := m*h^2/16
  have he : 0 < e := by positivity
  refine ⟨e,he,?_⟩
  intro f f₁ f₂ f₃ g g₁ g₂ hf₁ hf₂ hf₃ hB hg₁ hg₂ hG hE x hx
  have hA : h ≤ (R-r)/4 := min_le_left _ _
  have hC : h ≤ m/(8*(L+1)) := min_le_right _ _
  have hb : 4*e/h^2 = m/4 := by
    dsimp [e]
    field_simp [hh.ne']
    ring
  have hCL := (le_div_iff₀ hLp).mp hC
  have hs : 2*h*L ≤ m/4 := by nlinarith only [hCL,hh]
  have hSubset : Icc x (x+2*h) ⊆ Icc l R := by
    intro t ht
    exact ⟨hx.1.trans ht.1,by linarith only [ht.2,hx.2,hA,hr]⟩
  refine negative_curvature_from_uniform_values (L := L) hh
    (fun t ht ↦ hf₁ t (hSubset ht)) (fun t ht ↦ hf₂ t (hSubset ht))
    (fun t ht ↦ hg₁ t (hSubset ht)) (fun t ht ↦ hg₂ t (hSubset ht))
    (fun t ht ↦ hG t (hSubset ht)) ?_ (fun t ht ↦ hE t (hSubset ht)) ?_
  · intro t ht
    have hnorm := norm_image_sub_le_of_norm_deriv_le_segment'
      (a := x) (b := x+2*h) (f := f₂) (f' := f₃) (C := L)
      (fun y hy ↦ (hf₃ y (hSubset hy)).hasDerivWithinAt)
      (fun y hy ↦ by simpa only [Real.norm_eq_abs] using hB y (hSubset (Ico_subset_Icc_self hy))) t ht
    have ht' : t-x ≤ 2*h := by linarith only [ht.2]
    rw [abs_sub_comm,←Real.norm_eq_abs]
    exact hnorm.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left ht' hL)
  · linarith only [hb,hs,hm]


/-- Uniform convergence of values and a common second-derivative bound also
transport a strict negative slope, including at the left endpoint. -/
theorem uniform_negative_slope_tolerance {l r R m L : ℝ}
    (hr : r < R) (hm : 0 < m) (hL : 0 ≤ L) :
    ∃ e > 0, ∀ {f f₁ f₂ g g₁ : ℝ → ℝ},
      (∀ t ∈ Icc l R, HasDerivAt f (f₁ t) t) →
      (∀ t ∈ Icc l R, HasDerivAt f₁ (f₂ t) t) →
      (∀ t ∈ Icc l R, |f₂ t| ≤ L) →
      (∀ t ∈ Icc l R, HasDerivAt g (g₁ t) t) →
      (∀ t ∈ Icc l R, g₁ t ≤ -m) →
      (∀ t ∈ Icc l R, |f t-g t| ≤ e) →
      ∀ x ∈ Icc l r, f₁ x < 0 := by
  let h := min ((R-r)/2) (m/(4*(L+1)))
  have hLp : 0 < 4*(L+1) := by linarith only [hL]
  have hh : 0 < h := lt_min (by linarith only [hr]) (div_pos hm hLp)
  let e := m*h/8
  have he : 0 < e := by positivity
  refine ⟨e,he,?_⟩
  intro f f₁ f₂ g g₁ hf₁ hf₂ hB hg₁ hG hE x hx
  have hA : h ≤ (R-r)/2 := min_le_left _ _
  have hC : h ≤ m/(4*(L+1)) := min_le_right _ _
  have hCL := (le_div_iff₀ hLp).mp hC
  have hs : h*L ≤ m/4 := by nlinarith only [hCL,hh]
  have h₀ : x < x+h := by linarith only [hh]
  have hSubset : Icc x (x+h) ⊆ Icc l R := by
    intro t ht
    exact ⟨hx.1.trans ht.1,by linarith only [ht.2,hx.2,hA,hr]⟩
  have hfc : ContinuousOn f (Icc x (x+h)) :=
    fun t ht ↦ (hf₁ t (hSubset ht)).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (Icc x (x+h)) :=
    fun t ht ↦ (hg₁ t (hSubset ht)).continuousAt.continuousWithinAt
  obtain ⟨u,hu,hU⟩ := exists_hasDerivAt_eq_slope f f₁ h₀ hfc
    (fun t ht ↦ hf₁ t (hSubset ⟨ht.1.le,ht.2.le⟩))
  obtain ⟨v,hv,hV⟩ := exists_hasDerivAt_eq_slope g g₁ h₀ hgc
    (fun t ht ↦ hg₁ t (hSubset ⟨ht.1.le,ht.2.le⟩))
  have hGap : f₁ u - g₁ v ≤ m/4 := by
    have hL' := (abs_le.mp (hE x (hSubset ⟨le_rfl,h₀.le⟩))).1
    have hR' := (abs_le.mp (hE (x+h) (hSubset ⟨h₀.le,le_rfl⟩))).2
    rw [hU,hV,show x+h-x = h by ring,←sub_div]
    apply (div_le_iff₀ hh).2
    dsimp [e] at hL' hR'
    linarith only [hL',hR']
  have hnorm := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := x) (b := x+h) (f := f₁) (f' := f₂) (C := L)
    (fun t ht ↦ (hf₂ t (hSubset ht)).hasDerivWithinAt)
    (fun t ht ↦ by simpa only [Real.norm_eq_abs] using hB t (hSubset (Ico_subset_Icc_self ht)))
    u ⟨hu.1.le,hu.2.le⟩
  have hhU : u-x ≤ h := by linarith only [hu.2]
  have hMove : f₁ x-f₁ u ≤ L*h := by
    apply (le_abs_self _).trans
    rw [abs_sub_comm,←Real.norm_eq_abs]
    exact hnorm.trans (mul_le_mul_of_nonneg_left hhU hL)
  have hG' := hG v (hSubset ⟨hv.1.le,hv.2.le⟩)
  linarith only [hMove,hGap,hG',hs,hm]

#print axioms uniform_negative_slope_tolerance

#print axioms uniform_negative_curvature_tolerance

#print axioms forwardSecond_witness
#print axioms negative_curvature_from_uniform_values
end MathProofs.SequentialRobustLearning
