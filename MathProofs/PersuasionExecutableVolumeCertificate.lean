import MathProofs.PersuasionRationalVolumeAlgorithm
import Mathlib.Data.Nat.Find

/-! Search actual rational bracket widths in increasing mesh order. The
termination proof is erased; only exact rational tests are evaluated. -/
namespace JointPriorBiasPersuasion
open Set MeasureTheory Matrix
variable {J : Type*} [Fintype J] [DecidableEq J] {d : ℕ}

def firstSmallVolumeBracket (A : Matrix J (Fin d) ℚ) (b : J → ℚ) (ε : ℚ)
    (h : ∃ n, rationalVolumeUpper A b n-rationalVolumeLower A b n<ε) : ℚ × ℚ :=
  let n := Nat.find h
  (rationalVolumeLower A b n,rationalVolumeUpper A b n)

noncomputable section

theorem rational_slack_slice_is_box_polytope (A : Matrix J (Fin d) ℚ) (b : J → ℚ) :
    affineMarginSlice (Icc (0:Fin d→ℝ) 1) (rationalPolytopeSlack A b) 0 =
      Icc (0:Fin d→ℝ) 1 ∩ rationalPolytope A b := by
  ext x
  constructor
  · intro hx
    refine ⟨hx.1,fun j ↦ ?_⟩
    have H := hx.2 j
    rw [rationalPolytopeSlack_apply] at H
    exact sub_nonneg.mp H
  · intro hx
    refine ⟨hx.1,fun j ↦ ?_⟩
    rw [rationalPolytopeSlack_apply]
    exact sub_nonneg.mpr (hx.2 j)

theorem volume_certificate_exact_and_terminates
    (A : Matrix J (Fin d) ℚ) (b : J → ℚ)
    (hn : ∀ j, ∃ x, rationalPolytopeSlack A b j x≠0) (ε : ℚ) (hε : 0<ε) :
    let bds := firstSmallVolumeBracket A b ε
      (rational_volume_gap_reaches_any_positive_tolerance A b hn ε hε)
    let C := Icc (0:Fin d→ℝ) 1 ∩ rationalPolytope A b
    (bds.1:ℝ)≤volume.real C ∧ volume.real C≤(bds.2:ℝ) ∧ bds.2-bds.1<ε := by
  let h := rational_volume_gap_reaches_any_positive_tolerance A b hn ε hε
  let n := Nat.find h
  have H := rational_box_volume_bounds A b n
  dsimp only at H ⊢
  rw [rational_slack_slice_is_box_polytope] at H
  exact ⟨H.1,H.2,Nat.find_spec h⟩

#print axioms volume_certificate_exact_and_terminates
end
end JointPriorBiasPersuasion
