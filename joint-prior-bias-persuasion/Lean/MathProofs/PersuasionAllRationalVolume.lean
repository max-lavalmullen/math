import MathProofs.PersuasionExecutableVolumeCertificate
import MathProofs.PersuasionTightenedChartCandidate

/-! Exact rational volume brackets even with zero or duplicate rows.
A zero-slack row is dropped computationally; a nonzero constant slack
remains a valid affine constraint. -/
namespace JointPriorBiasPersuasion
open Set MeasureTheory Matrix
variable {J : Type*} [Fintype J] [DecidableEq J] {d : ℕ}

def nontrivialSlack (A : Matrix J (Fin d) ℚ) (b : J → ℚ) (j : J) : Prop :=
  b j ≠ 0 ∨ ∃ i, A j i ≠ 0

instance (A : Matrix J (Fin d) ℚ) (b : J → ℚ) (j : J) :
    Decidable (nontrivialSlack A b j) :=
  inferInstanceAs (Decidable (b j ≠ 0 ∨ ∃ i, A j i ≠ 0))

abbrev NontrivialSlackRows (A : Matrix J (Fin d) ℚ) (b : J → ℚ) :=
  {j // nontrivialSlack A b j}

def trimVolumeMatrix (A : Matrix J (Fin d) ℚ) (b : J → ℚ) :
    Matrix (NontrivialSlackRows A b) (Fin d) ℚ :=
  Matrix.of fun j ↦ A j.val

def trimVolumeTarget (A : Matrix J (Fin d) ℚ) (b : J → ℚ) :
    NontrivialSlackRows A b → ℚ := fun j ↦ b j.val

theorem trimVolumeRows_real (A : Matrix J (Fin d) ℚ) (b : J → ℚ)
    (j : NontrivialSlackRows A b) (x : Fin d → ℝ) :
    rationalRowsReal (trimVolumeMatrix A b) j x=rationalRowsReal A j.val x := rfl

theorem trivialSlackRows_real (A : Matrix J (Fin d) ℚ) (b : J → ℚ)
    (j : J) (h : ¬nontrivialSlack A b j) (x : Fin d → ℝ) :
    rationalRowsReal A j x=0 ∧ b j=0 := by
  have hb : b j=0 := not_ne_iff.mp fun h' ↦ h (Or.inl h')
  have hA (i : Fin d) : A j i=0 := not_ne_iff.mp fun h' ↦ h (Or.inr ⟨i,h'⟩)
  exact ⟨by simp [rationalRowsReal_eq,Matrix.mulVec,dotProduct,hA],hb⟩

theorem trimVolumeRows_preserve (A : Matrix J (Fin d) ℚ) (b : J → ℚ) :
    rationalPolytope (trimVolumeMatrix A b) (trimVolumeTarget A b)=rationalPolytope A b := by
  ext x
  constructor
  · intro hx j
    by_cases hj : nontrivialSlack A b j
    · exact hx ⟨j,hj⟩
    · obtain ⟨h,z⟩ := trivialSlackRows_real A b j hj x
      change rationalRowsReal A j x≤(b j:ℝ)
      simp [h,z]
  · intro hx j
    exact hx j.val

theorem trimVolumeRows_nontrivial (A : Matrix J (Fin d) ℚ) (b : J → ℚ)
    (j : NontrivialSlackRows A b) :
    ∃ x, rationalPolytopeSlack (trimVolumeMatrix A b) (trimVolumeTarget A b) j x≠0 := by
  have H (x : Fin d → ℝ) :
      rationalPolytopeSlack (trimVolumeMatrix A b) (trimVolumeTarget A b) j x =
        (b j.val:ℝ)-rationalRowsReal A j.val x := by
    rw [rationalPolytopeSlack_apply]
    change (trimVolumeTarget A b j:ℝ)-rationalRowsReal (trimVolumeMatrix A b) j x=_
    rw [trimVolumeRows_real]
    rfl
  rcases j.prop with hb | ⟨i,hi⟩
  · refine ⟨0,?_⟩
    rw [H,map_zero,sub_zero]
    exact_mod_cast hb
  · by_cases hb : b j.val=0
    · refine ⟨(fun k ↦ if i=k then 1 else 0),?_⟩
      have hE : rationalRowsReal A j.val (fun k ↦ if i=k then 1 else 0)=(A j.val i:ℝ) := by
        rw [rationalRowsReal_eq,Matrix.mulVec,dotProduct]
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk
          simp [Ne.symm hk]
        · simp
      rw [H,hE,hb,Rat.cast_zero,zero_sub,neg_ne_zero]
      exact_mod_cast hi
    · refine ⟨0,?_⟩
      rw [H,map_zero,sub_zero]
      exact_mod_cast hb

def anyRationalVolumeBracket (A : Matrix J (Fin d) ℚ) (b : J → ℚ) (ε : ℚ) (hε : 0<ε) :
    ℚ × ℚ :=
  firstSmallVolumeBracket (trimVolumeMatrix A b) (trimVolumeTarget A b) ε
    (rational_volume_gap_reaches_any_positive_tolerance _ _ (trimVolumeRows_nontrivial A b) ε hε)

theorem anyRationalVolumeBracket_spec (A : Matrix J (Fin d) ℚ) (b : J → ℚ) (ε : ℚ) (hε : 0<ε) :
    let bd := anyRationalVolumeBracket A b ε hε
    let Q := Icc (0:Fin d→ℝ) 1 ∩ rationalPolytope A b
    (bd.1:ℝ)≤volume.real Q ∧ volume.real Q≤(bd.2:ℝ) ∧ bd.2-bd.1<ε := by
  have h := volume_certificate_exact_and_terminates (trimVolumeMatrix A b) (trimVolumeTarget A b)
    (trimVolumeRows_nontrivial A b) ε hε
  dsimp only at h ⊢
  rw [trimVolumeRows_preserve] at h
  exact h

theorem coordinateSimplex_subset_unit_box : coordinateSimplex d ⊆ Icc (0:Fin d→ℝ) 1 := by
  intro x hx
  exact ⟨hx.1,fun i ↦ (Finset.single_le_sum (fun k _ ↦ hx.1 k) (Finset.mem_univ i)).trans hx.2⟩

def trialVolumeBracket {m : ℕ} (v : Fin m → RationalRow d) (δ ε : ℚ) (hε : 0<ε) : ℚ × ℚ :=
  anyRationalVolumeBracket (chartRows (candidateMatrix v)) (chartTargets (candidateTarget v δ)) ε hε

theorem trialVolumeBracket_spec {m : ℕ} (v : Fin m → RationalRow d) (δ ε : ℚ) (hε : 0<ε) :
    let bd := trialVolumeBracket v δ ε hε
    (bd.1:ℝ)≤volume.real (tightenedChartCandidate v δ) ∧
      volume.real (tightenedChartCandidate v δ)≤(bd.2:ℝ) ∧ bd.2-bd.1<ε := by
  have hs : tightenedChartCandidate v δ ⊆ Icc (0:Fin d→ℝ) 1 := fun x hx ↦
    coordinateSimplex_subset_unit_box ((tightenedChartCandidate_iff v δ x).mp hx).1
  have h := anyRationalVolumeBracket_spec (chartRows (candidateMatrix v))
    (chartTargets (candidateTarget v δ)) ε hε
  have e : Icc (0:Fin d→ℝ) 1 ∩ rationalPolytope (chartRows (candidateMatrix v))
      (chartTargets (candidateTarget v δ)) = tightenedChartCandidate v δ :=
    inter_eq_right.mpr hs
  simpa only [e,trialVolumeBracket] using h

def domainVolumeBracket (d : ℕ) (ε : ℚ) (hε : 0<ε) : ℚ × ℚ :=
  anyRationalVolumeBracket (chartRows (0 : Matrix (Fin 0) (Fin d) ℚ))
    (chartTargets (fun i : Fin 0 ↦ i.elim0)) ε hε

theorem domainVolumeBracket_spec (d : ℕ) (ε : ℚ) (hε : 0<ε) :
    let bd := domainVolumeBracket d ε hε
    (bd.1:ℝ)≤volume.real (coordinateSimplex d) ∧
      volume.real (coordinateSimplex d)≤(bd.2:ℝ) ∧ bd.2-bd.1<ε := by
  let A : Matrix (Fin 0) (Fin d) ℚ := 0
  let b : Fin 0 → ℚ := Fin.elim0
  have h := anyRationalVolumeBracket_spec (chartRows A) (chartTargets b) ε hε
  have e : fittedChartPolytope A b=coordinateSimplex d := by
    ext x
    rw [fittedChartPolytope_iff]
    exact ⟨And.left,fun hx ↦ ⟨hx,fun i ↦ Fin.elim0 i⟩⟩
  have e' : Icc (0:Fin d→ℝ) 1 ∩ rationalPolytope (chartRows A) (chartTargets b) =
      coordinateSimplex d :=
    (show Icc (0:Fin d→ℝ) 1 ∩ fittedChartPolytope A b = _ by
      rw [e,inter_eq_right.mpr coordinateSimplex_subset_unit_box])
  simpa only [e',domainVolumeBracket,A,b] using h

#print axioms trimVolumeRows_preserve
#print axioms anyRationalVolumeBracket_spec
#print axioms trialVolumeBracket_spec
#print axioms domainVolumeBracket_spec
end JointPriorBiasPersuasion
