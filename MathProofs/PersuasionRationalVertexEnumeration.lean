import MathProofs.PersuasionPolytopeVertexBound
import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! All vertices touched by template certification can be found using
exact rational arithmetic. Enumerate finitely many active-row sets, solve
the Gram normal equations by Cramer, and check feasibility and tightness. -/
namespace JointPriorBiasPersuasion
open Matrix Set
open scoped Matrix
variable {J D : Type*} [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]

def rationalMaskMatrix (A : Matrix J D ℚ) (s : Finset J) : Matrix J D ℚ :=
  Matrix.of fun j i ↦ if j ∈ s then A j i else 0

def rationalMaskTarget (b : J → ℚ) (s : Finset J) (j : J) : ℚ :=
  if j ∈ s then b j else 0

def rationalGram (A : Matrix J D ℚ) (s : Finset J) : Matrix D D ℚ :=
  (rationalMaskMatrix A s)ᵀ * rationalMaskMatrix A s

def rationalGramTarget (A : Matrix J D ℚ) (b : J → ℚ) (s : Finset J) : D → ℚ :=
  (rationalMaskMatrix A s)ᵀ *ᵥ rationalMaskTarget b s

def cramerCandidate (A : Matrix J D ℚ) (b : J → ℚ) (s : Finset J) (i : D) : ℚ :=
  (rationalGram A s).cramer (rationalGramTarget A b s) i / (rationalGram A s).det

def certifiedRationalVertex (A : Matrix J D ℚ) (b : J → ℚ) (s : Finset J) : Option (D → ℚ) :=
  let x := cramerCandidate A b s
  if (rationalGram A s).det ≠ 0 ∧ (∀ j, (A *ᵥ x) j ≤ b j) ∧
      (∀ j ∈ s, (A *ᵥ x) j=b j) then some x else none

noncomputable def rationalRowsReal (A : Matrix J D ℚ) (j : J) : (D → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj j).comp (A.map (Rat.castHom ℝ)).mulVecLin

abbrev rationalPolytope (A : Matrix J D ℚ) (b : J → ℚ) : Set (D → ℝ) :=
  finiteHalfspacePolytope (rationalRowsReal A) (fun j ↦ (b j:ℝ))

abbrev castVertex (x : D → ℚ) : D → ℝ :=
  fun i ↦ (x i:ℝ)

theorem rationalRowsReal_eq (A : Matrix J D ℚ) (x : D → ℝ) (j : J) :
    rationalRowsReal A j x = ((A.map (Rat.castHom ℝ)) *ᵥ x) j := rfl

theorem cast_masked_mulVec_apply (A : Matrix J D ℚ) (s : Finset J) (x : D → ℝ) (j : J) :
    (((rationalMaskMatrix A s).map (Rat.castHom ℝ)) *ᵥ x) j =
      if j ∈ s then rationalRowsReal A j x else 0 := by
  simp only [rationalRowsReal_eq,Matrix.mulVec,dotProduct,Matrix.map_apply]
  by_cases h : j ∈ s <;> simp [rationalMaskMatrix,h]

theorem cramerCandidate_solves (A : Matrix J D ℚ) (b : J → ℚ) (s : Finset J)
    (h : (rationalGram A s).det ≠ 0) :
    rationalGram A s *ᵥ cramerCandidate A b s=rationalGramTarget A b s := by
  have hx : cramerCandidate A b s =
      (rationalGram A s).det⁻¹ • (rationalGram A s).cramer (rationalGramTarget A b s) := by
    funext i
    simp [cramerCandidate,div_eq_mul_inv,mul_comm]
  rw [hx,Matrix.mulVec_smul,Matrix.mulVec_cramer,smul_smul,inv_mul_cancel₀ h,one_smul]

theorem active_gram_nonsingular (A : Matrix J D ℚ) (b : J → ℚ) (x : D → ℝ)
    (hx : x ∈ (rationalPolytope A b).extremePoints ℝ)
    (s : Finset J) (hs : ∀ j, j∈s ↔ rationalRowsReal A j x=(b j:ℝ)) :
    (rationalGram A s).det ≠ 0 := by
  let M := (rationalMaskMatrix A s).map (Rat.castHom ℝ)
  have HG : (rationalGram A s).map (Rat.castHom ℝ) = Mᵀ*M := by
    unfold rationalGram M
    rw [Matrix.map_mul (f:=Rat.castHom ℝ)]
    rfl
  intro h
  have HC : ((rationalGram A s).det:ℝ) =
      ((rationalGram A s).map (Rat.castHom ℝ)).det := Rat.cast_det _
  have hd : (Mᵀ*M).det=0 := by rw [← HG,← HC,h,Rat.cast_zero]
  obtain ⟨v,hv,hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have hk : v ∈ LinearMap.ker (Mᵀ*M).mulVecLin := by
    simpa only [LinearMap.mem_ker,Matrix.mulVecLin_apply] using hv0
  have hm : M *ᵥ v=0 := by
    rw [Matrix.ker_mulVecLin_transpose_mul_self] at hk
    simpa only [LinearMap.mem_ker,Matrix.mulVecLin_apply] using hk
  refine hv (extreme_point_active_rows_separate _ _ hx v fun j hj ↦ ?_)
  have he := congrFun hm j
  change ((rationalMaskMatrix A s).map (Rat.castHom ℝ) *ᵥ v) j=0 at he
  rwa [cast_masked_mulVec_apply,if_pos ((hs j).2 hj)] at he

theorem extremePoint_found_by_rational_enumeration (A : Matrix J D ℚ) (b : J → ℚ) (x : D → ℝ)
    (hx : x ∈ (rationalPolytope A b).extremePoints ℝ) :
    ∃ s : Finset J, ∃ q : D → ℚ, certifiedRationalVertex A b s=some q ∧ castVertex q=x := by
  classical
  let s := activeHalfspaceRows (rationalRowsReal A) (fun j ↦ (b j:ℝ)) x
  have hs : ∀ j, j∈s ↔ rationalRowsReal A j x=(b j:ℝ) := fun j ↦ mem_activeHalfspaceRows _ _ _ j
  let M := (rationalMaskMatrix A s).map (Rat.castHom ℝ)
  let G := (rationalGram A s).map (Rat.castHom ℝ)
  let h := active_gram_nonsingular A b x hx s hs
  let q := cramerCandidate A b s
  have HG : G = Mᵀ*M := by
    unfold G rationalGram M
    rw [Matrix.map_mul (f:=Rat.castHom ℝ)]
    rfl
  have hMx : M *ᵥ x=fun j ↦ (rationalMaskTarget b s j:ℝ) := by
    funext j
    change (((rationalMaskMatrix A s).map (Rat.castHom ℝ)) *ᵥ x) j=_
    rw [cast_masked_mulVec_apply]
    by_cases hj : j∈s
    · simpa [rationalMaskTarget,hj] using (hs j).1 hj
    · simp [rationalMaskTarget,hj]
  have hxG : G *ᵥ x = fun i ↦ (rationalGramTarget A b s i:ℝ) := by
    rw [HG,← Matrix.mulVec_mulVec,hMx]
    unfold rationalGramTarget M
    funext i
    exact (RingHom.map_mulVec (Rat.castHom ℝ) _ _ i).symm
  have hqG : G *ᵥ castVertex q = fun i ↦ (rationalGramTarget A b s i:ℝ) := by
    funext i
    have hi := RingHom.map_mulVec (Rat.castHom ℝ) (rationalGram A s) q i
    rw [cramerCandidate_solves A b s h] at hi
    exact hi.symm
  have HC : ((rationalGram A s).det:ℝ)=G.det := Rat.cast_det _
  have hdet : G.det ≠ 0 := by
    rw [← HC]
    exact_mod_cast h
  have heq : castVertex q=x :=
    (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det G).2
      (isUnit_iff_ne_zero.mpr hdet))) (hqG.trans hxG.symm)
  have hcast (j : J) :
      ((A *ᵥ q) j:ℝ)=rationalRowsReal A j x := by
    rw [rationalRowsReal_eq,← heq]
    exact RingHom.map_mulVec (Rat.castHom ℝ) A q j
  have hfeas : ∀ j, (A *ᵥ q) j ≤ b j := fun j ↦ Rat.cast_le.mp
    (by rw [hcast]; exact extremePoints_subset hx j)
  have htight : ∀ j ∈ s, (A *ᵥ q) j=b j := fun j hj ↦ Rat.cast_injective
    (by rw [hcast]; exact (hs j).1 hj)
  refine ⟨s,q,?_,heq⟩
  unfold certifiedRationalVertex
  rw [if_pos ⟨h,hfeas,htight⟩]

theorem rationally_enumerated_point_is_extreme (A : Matrix J D ℚ) (b : J → ℚ)
    (s : Finset J) (q : D → ℚ) (hq : certifiedRationalVertex A b s=some q) :
    castVertex q ∈ (rationalPolytope A b).extremePoints ℝ := by
  unfold certifiedRationalVertex at hq
  dsimp only at hq
  split at hq
  swap
  · contradiction
  rename_i h
  obtain ⟨hd,hfeas,htight⟩ := h
  cases hq
  let q := cramerCandidate A b s
  let x := castVertex q
  let M := (rationalMaskMatrix A s).map (Rat.castHom ℝ)
  let G := (rationalGram A s).map (Rat.castHom ℝ)
  have HG : G=Mᵀ*M := by
    unfold G rationalGram M
    rw [Matrix.map_mul (f:=Rat.castHom ℝ)]
    rfl
  have HC : ((rationalGram A s).det:ℝ)=G.det := Rat.cast_det _
  have hG : G.det ≠ 0 := by rw [← HC]; exact_mod_cast hd
  have hcont (j : J) : rationalRowsReal A j x=((A *ᵥ q) j:ℝ) := by
    rw [rationalRowsReal_eq]
    exact (RingHom.map_mulVec (Rat.castHom ℝ) A q j).symm
  apply mem_extremePoints_iff_left.mpr
  refine ⟨fun j ↦ ?_,fun u hu v hv hseg ↦ ?_⟩
  · show rationalRowsReal A j x ≤ (b j:ℝ)
    rw [hcont]
    exact Rat.cast_le.mpr (hfeas j)
  · obtain ⟨c,d,hc,hdd,hcd,he⟩ := hseg
    change c • u+d • v=x at he
    have hbinding (j : J) (hj : j∈s) : rationalRowsReal A j u=(b j:ℝ) := by
      have H := congrArg (rationalRowsReal A j) he
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hcont] at H
      have Ht : ((A *ᵥ q) j:ℝ)=(b j:ℝ) := by exact_mod_cast htight j hj
      rw [Ht] at H
      have hU := hu j
      have hV := hv j
      change rationalRowsReal A j u ≤ (b j:ℝ) at hU
      change rationalRowsReal A j v ≤ (b j:ℝ) at hV
      by_contra! hh
      have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_ne hU hh) hc
      have hle := mul_le_mul_of_nonneg_left hV hdd.le
      have hsum := add_lt_add_of_lt_of_le hlt hle
      rw [H,← add_mul,hcd,one_mul] at hsum
      exact (lt_irrefl _ hsum)
    have hMv : M *ᵥ (u-x)=0 := by
      funext j
      change ((rationalMaskMatrix A s).map (Rat.castHom ℝ) *ᵥ (u-x)) j=0
      rw [cast_masked_mulVec_apply]
      by_cases hj : j∈s
      · rw [if_pos hj,map_sub,hbinding j hj,hcont]
        exact sub_eq_zero.mpr (by exact_mod_cast (htight j hj).symm)
      · simp [hj]
    have hGv : G *ᵥ (u-x)=0 := by rw [HG,← Matrix.mulVec_mulVec,hMv,Matrix.mulVec_zero]
    have hi := Matrix.mulVec_injective_iff_isUnit.mpr (
      (Matrix.isUnit_iff_isUnit_det G).2 (isUnit_iff_ne_zero.mpr hG))
    exact sub_eq_zero.mp (hi (hGv.trans (Matrix.mulVec_zero G).symm))

theorem rational_vertex_enumeration_exact (A : Matrix J D ℚ) (b : J → ℚ) (x : D → ℝ) :
    x ∈ (rationalPolytope A b).extremePoints ℝ ↔
      ∃ s : Finset J, ∃ q : D → ℚ, certifiedRationalVertex A b s=some q ∧ castVertex q=x := by
  constructor
  · exact extremePoint_found_by_rational_enumeration A b x
  · rintro ⟨s,q,hq,rfl⟩
    exact rationally_enumerated_point_is_extreme A b s q hq

#print axioms active_gram_nonsingular
#print axioms extremePoint_found_by_rational_enumeration
#print axioms rational_vertex_enumeration_exact

end JointPriorBiasPersuasion
