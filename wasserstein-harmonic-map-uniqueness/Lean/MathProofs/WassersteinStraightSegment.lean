import Mathlib.Analysis.Normed.Module.Basic
import MathProofs.WassersteinRationalPlaqueGeometry

/-! Straight interior chords form an open set in the source-displacement
product; membership checks the whole segment, not just its endpoints. -/
open Set Filter
open scoped Topology
namespace WassersteinHarmonicMapUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def straightInterior (Ω : Set E) (x w : E) : Prop :=
  ∀ u ∈ Icc (0:ℝ) 1, x+u • w ∈ Ω

theorem straightInterior_start {Ω : Set E} {x w : E} (h : straightInterior Ω x w) : x ∈ Ω := by
  simpa using h 0 ⟨le_rfl,zero_le_one⟩

theorem straightInterior_end {Ω : Set E} {x w : E} (h : straightInterior Ω x w) : x+w ∈ Ω := by
  simpa using h 1 ⟨zero_le_one,le_rfl⟩

theorem straightInterior_open {Ω : Set E} (oΩ : IsOpen Ω) :
    IsOpen {p : E×E | straightInterior Ω p.1 p.2} :=
  isOpen_continuous_closed_line_slab
    (A:=fun u : (E×E)×ℝ ↦ u.1.1+u.2 • u.1.2)
    ((continuous_fst.comp continuous_fst).add
      (continuous_snd.smul (continuous_snd.comp continuous_fst))) oΩ 0 1

theorem straight_chord_line {Z : Type*} {A : Z×ℝ → E} {e : E}
    (line : ∀ x t, A (x,t) = A (x,0)+t • e)
    (x : Z) (t u : ℝ) :
    A (x,t+u) = A (x,t)+u • e := by
  rw [line x (t+u),line x t,add_smul,add_assoc]

theorem straightInterior_iff_line {Z : Type*} {A : Z×ℝ → E} {e : E}
    (line : ∀ x t, A (x,t) = A (x,0)+t • e)
    {Ω : Set E} (x : Z) (t : ℝ) {h : ℝ} (h0 : 0 < h) :
    straightInterior Ω (A (x,t)) (h • e) ↔ ∀ u ∈ Icc t (t+h), A (x,u) ∈ Ω := by
  constructor
  · intro inside u hu
    have hi : (u-t)/h ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hu.1) h0.le,(div_le_one h0).mpr (by linarith [hu.2])⟩
    have eq : t+(u-t)/h*h=u := by rw [div_mul_cancel₀ _ h0.ne']; ring
    simpa only [smul_smul,← straight_chord_line line,eq] using inside _ hi
  · intro inside u hu
    have hh : t+u*h ∈ Icc t (t+h) :=
      ⟨le_add_of_nonneg_right (mul_nonneg hu.1 h0.le),add_le_add_left
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hu.2 h0.le) _⟩
    simpa only [straight_chord_line line,smul_smul] using inside _ hh

#print axioms straightInterior_open
#print axioms straightInterior_iff_line
end WassersteinHarmonicMapUniqueness
