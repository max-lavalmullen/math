import MathProofs.PersuasionExecutableCellTrial

/-! Turn an accepted closed rational cell into a rational polytope of
strict winners. The known candidate seed is used for contraction, with
an exact affine rewrite of every coefficient and no new queries. -/
namespace JointPriorBiasPersuasion
open Set Matrix
variable {d : ℕ} {J : Type*} [Fintype J]

def contractedRationalTarget (A : Matrix J (Fin d) ℚ) (b : J → ℚ)
    (q : Fin d → ℚ) (t : ℚ) (j : J) : ℚ :=
  (1-t)*b j+t*(A *ᵥ q) j

theorem contractedRationalTarget_cast [DecidableEq J] (A : Matrix J (Fin d) ℚ)
    (b : J → ℚ) (q : Fin d → ℚ) (t : ℚ) (j : J) :
    (contractedRationalTarget A b q t j:ℝ)=
      (1-(t:ℝ))*(b j:ℝ)+(t:ℝ)*rationalRowsReal A j (ratVector q) := by
  have h := RingHom.map_mulVec (Rat.castHom ℝ) A q j
  change ((A *ᵥ q) j:ℝ)=rationalRowsReal A j (ratVector q) at h
  simp only [contractedRationalTarget,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,h]

theorem rational_polytope_homothety [DecidableEq J] (A : Matrix J (Fin d) ℚ)
    (b : J → ℚ) (q : Fin d → ℚ) (t : ℚ) (ht : t<1) :
    rationalPolytope A (contractedRationalTarget A b q t)=
      contractToward (rationalPolytope A b) (ratVector q) (t:ℝ) := by
  have ht' : (t:ℝ)<1 := by exact_mod_cast ht
  have ht₁ := sub_pos.mpr ht'
  ext y
  constructor
  · intro hy
    let x := (1-(t:ℝ))⁻¹ • (y-(t:ℝ) • ratVector q)
    have hxy : (1-(t:ℝ)) • x+(t:ℝ) • ratVector q=y := by
      dsimp [x]
      rw [smul_smul,mul_inv_cancel₀ ht₁.ne',one_smul,sub_add_cancel]
    refine ⟨x,fun j ↦ ?_,hxy⟩
    have H := hy j
    change rationalRowsReal A j y≤(contractedRationalTarget A b q t j:ℝ) at H
    have hcalc : rationalRowsReal A j y =
        (1-(t:ℝ))*rationalRowsReal A j x+(t:ℝ)*rationalRowsReal A j (ratVector q) :=
      calc
        _ = rationalRowsReal A j ((1-(t:ℝ)) • x+(t:ℝ) • ratVector q) := congrArg _ hxy.symm
        _ = _ := by
          rw [map_add,LinearMap.map_smul (rationalRowsReal A j) (1-(t:ℝ)) x,
            LinearMap.map_smul (rationalRowsReal A j) (t:ℝ) (ratVector q),smul_eq_mul,smul_eq_mul]
    rw [contractedRationalTarget_cast,hcalc] at H
    exact le_of_mul_le_mul_left (le_of_add_le_add_right H) ht₁
  · rintro ⟨x,hx,rfl⟩ j
    change rationalRowsReal A j ((1-(t:ℝ)) • x+(t:ℝ) • ratVector q)≤(contractedRationalTarget A b q t j:ℝ)
    rw [contractedRationalTarget_cast,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hx j) ht₁.le) _

def contractedCandidateRows {m : ℕ} (r : RationalTrialCandidate d m) :
    Matrix ((Fin d ⊕ Unit) ⊕ ((Fin d ⊕ Unit) ⊕ Fin m)) (Fin d) ℚ :=
  chartRows (candidateMatrix r.rows)

def contractedCandidateTargets {m : ℕ} (r : RationalTrialCandidate d m) (θ : ℚ) :
    ((Fin d ⊕ Unit) ⊕ ((Fin d ⊕ Unit) ⊕ Fin m)) → ℚ :=
  contractedRationalTarget (contractedCandidateRows r)
    (chartTargets (candidateTarget r.rows r.inset)) r.seed θ

theorem contractedCandidate_body {m : ℕ} (r : RationalTrialCandidate d m) (θ : ℚ) (hθ : θ<1) :
    rationalPolytope (contractedCandidateRows r) (contractedCandidateTargets r θ)=
      contractToward r.body (ratVector r.seed) (θ:ℝ) := rational_polytope_homothety _ _ _ _ hθ

theorem contractedCandidate_strict_sound {m : ℕ} {K : Type*} [Fintype K]
    (r : RationalTrialCandidate d m) (θ : ℚ) (hθ₀ : 0<θ) (hθ₁ : θ<1)
    (f : K → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (hc : r.body⊆keepAffineComparisons (coordinateSimplex d) f Finset.univ)
    (p : Fin d → ℝ) (hp : ∀ k, 0<f k p) (hs : candidateSeedPasses r.rows r.inset r.seed) :
    let Q := rationalPolytope (contractedCandidateRows r) (contractedCandidateTargets r θ)
    Q⊆r.body ∧ (∀ x∈Q,∀ k, 0<f k x) ∧
      (∀ x∈r.body,∃ y∈Q,dist x y≤(θ:ℝ)) := by
  dsimp only
  rw [contractedCandidate_body r θ hθ₁]
  have hθa : (0:ℝ)<(θ:ℝ) := by exact_mod_cast hθ₀
  have hθb : (θ:ℝ)≤1 := by exact_mod_cast hθ₁.le
  exact passing_cell_contraction_strict_close f r.body hc
    (finiteHalfspacePolytope_convex _ _) p (ratVector r.seed) hp
    (candidateSeedPasses_interior _ _ _ hs) (θ:ℝ) hθa hθb

#print axioms rational_polytope_homothety
#print axioms contractedCandidate_strict_sound
end JointPriorBiasPersuasion
