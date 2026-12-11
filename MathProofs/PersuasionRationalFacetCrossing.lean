import MathProofs.PersuasionRationalSeeds
import Mathlib.Analysis.Normed.Module.Convex

/-! Rational isolating chord for a facet in local affine coordinates.
The entire chord stays in the specified neighborhood and has a unique crossing. -/
open scoped BigOperators
namespace JointPriorBiasPersuasion
open Set Metric
noncomputable section
variable {I : Type*} [Fintype I]

def ratVector (q : I → ℚ) : I → ℝ := fun i ↦ q i

def chord (p q : I → ℝ) (t : ℝ) : I → ℝ := (1-t) • p + t • q

theorem rational_isolating_facet_chord (f : (I → ℝ) →L[ℝ] ℝ) (p v : I → ℝ)
    (hv : 0 < f v) (U : Set (I → ℝ)) (hU : IsOpen U) (hp : p ∈ U) {d : ℝ} (hd : 0 < d) :
    ∃ (q₀ q₁ : I → ℚ), f (ratVector q₀) < f p ∧ f p < f (ratVector q₁) ∧
      (∀ s ∈ Icc (0:ℝ) 1, chord (ratVector q₀) (ratVector q₁) s ∈ U ∩ ball p d) ∧
      ∃! s : ℝ, s ∈ Ioo (0:ℝ) 1 ∧ f (chord (ratVector q₀) (ratVector q₁) s) = f p := by
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp hU p hp
  let ρ := min r d
  have hρ : 0 < ρ := lt_min hr hd
  have hρr : ρ ≤ r := min_le_left _ _
  have hρd : ρ ≤ d := min_le_right _ _
  let t := ρ / (2*(‖v‖+1))
  have hden : 0 < 2*(‖v‖+1) := by positivity
  have ht : 0 < t := div_pos hρ hden
  have hsmall : t*‖v‖ < ρ := by
    dsimp [t]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hden).2
    nlinarith [mul_nonneg hρ.le (norm_nonneg v)]
  let z₀ := p-t • v
  let z₁ := p+t • v
  have hz₀ : z₀ ∈ ball p ρ := by
    rw [mem_ball,dist_eq_norm,show z₀-p = -(t • v) by dsimp [z₀]; abel,
      norm_neg,norm_smul,Real.norm_of_nonneg ht.le]
    exact hsmall
  have hz₁ : z₁ ∈ ball p ρ := by
    rw [mem_ball,dist_eq_norm,show z₁-p = t • v by dsimp [z₁]; abel,
      norm_smul,Real.norm_of_nonneg ht.le]
    exact hsmall
  have hf₀ : f z₀ < f p := by
    rw [show z₀ = p-t • v from rfl,map_sub,map_smul,smul_eq_mul]
    linarith [mul_pos ht hv]
  have hf₁ : f p < f z₁ := by
    rw [show z₁ = p+t • v from rfl,map_add,map_smul,smul_eq_mul]
    linarith [mul_pos ht hv]
  have hdense : DenseRange (ratVector (I:=I)) :=
    DenseRange.piMap (fun _ : I ↦ Rat.denseRange_cast)
  obtain ⟨q₀,hq₀⟩ := hdense.exists_mem_open
    (isOpen_ball.inter (isOpen_lt f.continuous continuous_const))
    ⟨z₀,hz₀,hf₀⟩
  obtain ⟨q₁,hq₁⟩ := hdense.exists_mem_open
    (isOpen_ball.inter (isOpen_lt continuous_const f.continuous))
    ⟨z₁,hz₁,hf₁⟩
  let a := f (ratVector q₀)
  let b := f (ratVector q₁)
  have ha : a < f p := hq₀.2
  have hb : f p < b := hq₁.2
  refine ⟨q₀,q₁,ha,hb,?_,?_⟩
  · intro s hs
    have h : chord (ratVector q₀) (ratVector q₁) s ∈ ball p ρ :=
      (convex_ball p ρ) hq₀.1 hq₁.1 (sub_nonneg.mpr hs.2) hs.1 (by ring)
    exact ⟨hrU (ball_subset_ball hρr h), ball_subset_ball hρd h⟩
  · let s := (f p-a)/(b-a)
    have hab : 0 < b-a := sub_pos.mpr (ha.trans hb)
    have hch (x : ℝ) : f (chord (ratVector q₀) (ratVector q₁) x) = (1-x)*a+x*b := by
      simp [chord,a,b]
    refine ⟨s,⟨⟨div_pos (sub_pos.mpr ha) hab,(div_lt_one hab).2 (by linarith)⟩,?_⟩,?_⟩
    · rw [hch]
      dsimp [s]
      field_simp [hab.ne']
      ring
    · intro x hx
      have heq := hx.2
      rw [hch] at heq
      exact (eq_div_iff hab.ne').2 (by linarith [heq])

#print axioms rational_isolating_facet_chord


theorem fixed_rational_facet_chords_preserve_minor {J : Type*} [Fintype J]
    (f : (I → ℝ) →L[ℝ] ℝ) (v : I → ℝ) (hv : 0 < f v)
    (p : J → I → ℝ) (U : J → Set (I → ℝ)) (ho : ∀ j, IsOpen (U j))
    (hp : ∀ j, p j ∈ U j)
    (D : (J → I → ℝ) → ℝ) (hD : Continuous D) (hDp : D p ≠ 0) :
    ∃ q₀ q₁ : J → I → ℚ,
      (∀ j, f (ratVector (q₀ j)) < f (p j) ∧ f (p j) < f (ratVector (q₁ j))) ∧
      (∀ j s, s ∈ Icc (0:ℝ) 1 →
        chord (ratVector (q₀ j)) (ratVector (q₁ j)) s ∈ U j) ∧
      (∀ j, ∃! s : ℝ, s ∈ Ioo (0:ℝ) 1 ∧
        f (chord (ratVector (q₀ j)) (ratVector (q₁ j)) s) = f (p j)) ∧
      (∀ s : J → ℝ, (∀ j, s j ∈ Icc (0:ℝ) 1) →
        D (fun j ↦ chord (ratVector (q₀ j)) (ratVector (q₁ j)) (s j)) ≠ 0) := by
  have hO : IsOpen {z | D z ≠ 0} := isOpen_ne_fun hD continuous_const
  obtain ⟨r,hr,hrb⟩ := Metric.isOpen_iff.mp hO p hDp
  have hd : 0 < r/2 := by linarith
  choose q₀ q₁ h₀ h₁ hc he using fun j ↦
    rational_isolating_facet_chord f (p j) v hv (U j) (ho j) (hp j) hd
  refine ⟨q₀,q₁,fun j ↦ ⟨h₀ j,h₁ j⟩,fun j s hs ↦ (hc j s hs).1,he,?_⟩
  intro s hs
  apply hrb
  rw [Metric.mem_ball,dist_eq_norm]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hd.le).2 (fun j ↦ ?_)) (by linarith)
  have h := (hc j (s j) (hs j)).2
  rw [Metric.mem_ball,dist_eq_norm] at h
  exact h.le

#print axioms fixed_rational_facet_chords_preserve_minor

end
end JointPriorBiasPersuasion
