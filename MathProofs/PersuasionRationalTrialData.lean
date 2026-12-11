import MathProofs.PersuasionQueryPlanComposition
import MathProofs.PersuasionTemplateEnumeration
import MathProofs.PersuasionNormalizedFacetFit
import MathProofs.PersuasionChartVertexCertificate

/-! The decoded rational geometry is data, not an oracle for fitted real rows.
All probed chart locations are rational and valid; coefficients use Cramer's
rule on the actual returned bisection endpoints. -/
namespace JointPriorBiasPersuasion
open Set Matrix
universe ua
variable {d : ℕ}

def rationalOpenChart (x : Fin d → ℚ) : Prop :=
  (∀ i, 0 < x i) ∧ (∑ i, x i) < 1

instance (x : Fin d → ℚ) : Decidable (rationalOpenChart x) :=
  inferInstanceAs (Decidable ((∀ i, 0 < x i) ∧ (∑ i, x i) < 1))

theorem rationalOpenChart_iff (x : Fin d → ℚ) :
    rationalOpenChart x ↔ ratVector x ∈ openCoordinateSimplex d := by
  change ((∀ i, 0 < x i) ∧ (∑ i,x i)<1) ↔
    ((∀ i, (0:ℝ)<(x i:ℝ)) ∧ (∑ i,(x i:ℝ))<1)
  constructor <;> rintro ⟨h₁,h₂⟩ <;>
    exact ⟨fun i ↦ by exact_mod_cast h₁ i,by exact_mod_cast h₂⟩

def rationalChord (x y : Fin d → ℚ) (t : ℚ) (i : Fin d) : ℚ :=
  (1-t)*x i+t*y i

theorem cast_rationalChord (x y : Fin d → ℚ) (t : ℚ) :
    ratVector (rationalChord x y t) = chord (ratVector x) (ratVector y) (t:ℝ) := by
  funext i
  simp [ratVector,rationalChord,chord]

def clippedRationalChord (x y : Fin d → ℚ) (t : ℚ) : Fin d → ℚ :=
  rationalChord x y (max 0 (min 1 t))

theorem cast_clippedRationalChord (x y : Fin d → ℚ) (t : ℚ) :
    ratVector (clippedRationalChord x y t) =
      clipCoordinateChord (ratVector x) (ratVector y) t := by
  rw [clippedRationalChord,cast_rationalChord]
  unfold clipCoordinateChord
  obtain ht|ht := le_total t 0
  · have hn : min 1 t = t := min_eq_right (ht.trans (by norm_num))
    have htr : (t:ℝ) ≤ 0 := by exact_mod_cast ht
    rw [hn,max_eq_left ht,Rat.cast_zero,min_eq_right (htr.trans (by norm_num)),max_eq_left htr]
  · obtain h₁|h₁ := le_total t 1
    · have htr : (0:ℝ) ≤ (t:ℝ) := by exact_mod_cast ht
      have h₁r : (t:ℝ) ≤ 1 := by exact_mod_cast h₁
      rw [min_eq_right h₁,max_eq_right ht,min_eq_right h₁r,max_eq_right htr]
    · have h₁r : (1:ℝ) ≤ (t:ℝ) := by exact_mod_cast h₁
      rw [min_eq_left h₁,max_eq_right (by norm_num),Rat.cast_one,min_eq_left h₁r,
        max_eq_right (by norm_num)]

theorem clippedRationalChord_valid (x y : Fin d → ℚ) (hx : rationalOpenChart x)
    (hy : rationalOpenChart y) (t : ℚ) : ratVector (clippedRationalChord x y t) ∈ coordinateSimplex d := by
  rw [cast_clippedRationalChord]
  let r := max 0 (min 1 (t:ℝ))
  have hr₀ : 0 ≤ r := le_max_left _ _
  have hr₁ : r ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  have hX := openChart_subset_closed d ((rationalOpenChart_iff x).1 hx)
  have hY := openChart_subset_closed d ((rationalOpenChart_iff y).1 hy)
  change chord (ratVector x) (ratVector y) r ∈ coordinateSimplex d
  refine ⟨fun i ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr hr₁) (hX.1 i))
    (mul_nonneg hr₀ (hY.1 i)),?_⟩
  change (∑ i, ((1-r)*ratVector x i+r*ratVector y i))≤1
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  calc
    _ ≤ (1-r)*1+r*1 := add_le_add (mul_le_mul_of_nonneg_left hX.2 (sub_nonneg.mpr hr₁))
      (mul_le_mul_of_nonneg_left hY.2 hr₀)
    _ = 1 := by ring

def rationalFacetDesign (p : Fin d → Fin d → ℚ) (pivot : Fin d) : Matrix (Fin d) (Fin d) ℚ :=
  Matrix.of fun i j ↦ if j=pivot then 1 else p i j

theorem cast_rationalFacetDesign (p : Fin d → Fin d → ℚ) (pivot : Fin d) :
    (rationalFacetDesign p pivot).map (Rat.castHom ℝ) =
      facetDesignMatrix (fun i ↦ ratVector (p i)) pivot := by
  ext i j
  by_cases h : j=pivot <;> simp [rationalFacetDesign,facetDesignMatrix,ratVector,h]

def rationalFacetCoefficients (p : Fin d → Fin d → ℚ) (pivot : Fin d) (i : Fin d) : ℚ :=
  let A := rationalFacetDesign p pivot
  (A.cramer (fun j ↦ p j pivot) i) / A.det

theorem cast_rationalFacetCoefficients (p : Fin d → Fin d → ℚ) (pivot : Fin d) :
    ratVector (rationalFacetCoefficients p pivot) =
      fitCoefficients (observedFacetFitData (fun i ↦ ratVector (p i)) pivot) := by
  funext i
  let A := rationalFacetDesign p pivot
  let M := facetDesignMatrix (fun i ↦ ratVector (p i)) pivot
  change ((A.cramer (fun j ↦ p j pivot) i / A.det:ℚ):ℝ) =
    M.cramer (fun j ↦ (p j pivot:ℝ)) i / M.det
  rw [Rat.cast_div,Matrix.cramer_apply,Matrix.cramer_apply]
  have hM : A.map (Rat.castHom ℝ)=M := cast_rationalFacetDesign p pivot
  have hd : (A.det:ℝ)=M.det := (Rat.cast_det A).trans (congrArg Matrix.det hM)
  rw [hd]
  congr 1
  rw [Rat.cast_det]
  congr 1
  ext j k
  by_cases h : k=i <;> simp [h,← hM]

theorem rationalFacetDet_ne_iff (p : Fin d → Fin d → ℚ) (pivot : Fin d) :
    (rationalFacetDesign p pivot).det ≠ 0 ↔
      (facetDesignMatrix (fun i ↦ ratVector (p i)) pivot).det ≠ 0 := by
  have hd : ((rationalFacetDesign p pivot).det:ℝ) =
      (facetDesignMatrix (fun i ↦ ratVector (p i)) pivot).det :=
    (Rat.cast_det _).trans (congrArg Matrix.det (cast_rationalFacetDesign p pivot))
  rw [← hd]
  exact_mod_cast Iff.rfl

def rationalGraphNormal (v : Fin d → ℚ) (pivot i : Fin d) : ℚ :=
  if i=pivot then 1 else -v i

def rationalGraphScale (v : Fin d → ℚ) (pivot : Fin d) : ℚ :=
  Finset.univ.fold max 1 (fun i ↦ |rationalGraphNormal v pivot i|)

theorem rationalGraphScale_def (v : Fin d → ℚ) (pivot : Fin d) :
    (rationalGraphScale v pivot:ℝ) = graphFacetScale (ratVector v) pivot := by
  have hn (i : Fin d) : (rationalGraphNormal v pivot i:ℝ)=graphFacetNormal (ratVector v) pivot i := by
    by_cases h : i=pivot <;> simp [rationalGraphNormal,graphFacetNormal,ratVector,h]
  have hf (s : Finset (Fin d)) :
      ((s.fold max 1 (fun i ↦ |rationalGraphNormal v pivot i|):ℚ):ℝ) =
        s.fold max 1 (fun i ↦ ‖graphFacetNormal (ratVector v) pivot i‖) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
      rw [Finset.fold_insert his,Finset.fold_insert his,Rat.cast_max,Rat.cast_abs,hn,ih,
        Real.norm_eq_abs]
  rw [rationalGraphScale,hf]
  apply le_antisymm
  · apply (Finset.fold_max_le _).mpr
    exact ⟨graphFacetScale_ge_one _ _,fun i _ ↦ norm_le_pi_norm _ i⟩
  · change ‖graphFacetNormal (ratVector v) pivot‖≤_
    apply (pi_norm_le_iff_of_nonneg ((zero_le_one (α:=ℝ)).trans
      ((Finset.le_fold_max _).mpr (Or.inl le_rfl)))).2
    intro i
    exact (Finset.le_fold_max _).mpr (Or.inr ⟨i,Finset.mem_univ _,le_rfl⟩)

theorem facetResidual_eq_normal (v : Fin d → ℝ) (pivot : Fin d) (x : Fin d → ℝ) :
    facetResidual v pivot x=(∑ i,graphFacetNormal v pivot i*x i)-v pivot := by
  unfold facetResidual maskedFitAffine
  have h (i : Fin d) : graphFacetNormal v pivot i*x i=
      (if i=pivot then x i else 0)-((if i=pivot then 0 else v i)*x i) := by
    by_cases hi : i=pivot <;> simp [graphFacetNormal,hi]
  simp_rw [h]
  rw [Finset.sum_sub_distrib,Finset.sum_eq_single pivot]
  · simp [maskedFitLinear]; ring
  · intro i _ hi
    simp [hi]
  · simp

def rationalGraphResidual (v : Fin d → ℚ) (pivot : Fin d) (x : Fin d → ℚ) : ℚ :=
  (∑ i,rationalGraphNormal v pivot i*x i)-v pivot

def rationalGraphSign (v : Fin d → ℚ) (pivot : Fin d) (seed : Fin d → ℚ) : ℚ :=
  if 0 < rationalGraphResidual v pivot seed then 1 else -1

def rationalNormalizedFacet (v : Fin d → ℚ) (pivot : Fin d) (seed : Fin d → ℚ) :
    (Fin d → ℚ) × ℚ :=
  (fun i ↦ -(rationalGraphSign v pivot seed * rationalGraphNormal v pivot i /
    rationalGraphScale v pivot),
    -(rationalGraphSign v pivot seed * v pivot / rationalGraphScale v pivot))

theorem cast_rationalNormalizedFacet_slack (v : Fin d → ℚ) (pivot : Fin d)
    (seed : Fin d → ℚ) (x : Fin d → ℝ) :
    ((rationalNormalizedFacet v pivot seed).2:ℝ) -
      (∑ i,((rationalNormalizedFacet v pivot seed).1 i:ℝ)*x i) =
        orientedNormalizedFacet (ratVector v) pivot (ratVector seed) x := by
  have hn (i : Fin d) : (rationalGraphNormal v pivot i:ℝ)=graphFacetNormal (ratVector v) pivot i := by
    by_cases h : i=pivot <;> simp [rationalGraphNormal,graphFacetNormal,ratVector,h]
  have hs : (rationalGraphResidual v pivot seed:ℝ) =
      facetResidual (ratVector v) pivot (ratVector seed) := by
    rw [facetResidual_eq_normal]
    simp [rationalGraphResidual,hn,ratVector]
  have hi : 0 < rationalGraphResidual v pivot seed ↔
      0 < facetResidual (ratVector v) pivot (ratVector seed) := by
    rw [← hs]; exact_mod_cast Iff.rfl
  have H (c : ℚ) : ((-(c*v pivot/rationalGraphScale v pivot):ℚ):ℝ) -
      (∑ i,((-(c*rationalGraphNormal v pivot i/rationalGraphScale v pivot):ℚ):ℝ)*x i) =
        (c:ℝ)*(facetResidual (ratVector v) pivot x/graphFacetScale (ratVector v) pivot) := by
    push_cast
    simp only [hn,rationalGraphScale_def,neg_mul,Finset.sum_neg_distrib,sub_neg_eq_add]
    rw [facetResidual_eq_normal]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    simp only [ratVector]
    ring
  unfold rationalNormalizedFacet rationalGraphSign orientedNormalizedFacet
  by_cases h : 0 < rationalGraphResidual v pivot seed
  · simp only [if_pos h,if_pos (hi.mp h)]
    simpa using H 1
  · have h' := fun g ↦ h (hi.mpr g)
    simp only [if_neg h,if_neg h']
    simpa using H (-1)

#print axioms rationalOpenChart_iff
#print axioms clippedRationalChord_valid
#print axioms cast_rationalFacetCoefficients
#print axioms cast_rationalNormalizedFacet_slack
end JointPriorBiasPersuasion
