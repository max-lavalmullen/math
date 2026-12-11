import MathProofs.PersuasionRationalVertexEnumeration
import MathProofs.PersuasionExecutableCellTrial

/-! The exact feasibility decision and a finite candidate list for
linear optimization, using only rational arithmetic. No pointer to
an unverified numerical linear-programming oracle is required. -/
namespace JointPriorBiasPersuasion
open Set Matrix
variable {J D : Type*} [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]

def exactLPVertices (A : Matrix J D ℚ) (b : J → ℚ) : Finset (D → ℚ) :=
  (Finset.univ.powerset : Finset (Finset J)).biUnion fun s ↦
    match certifiedRationalVertex A b s with
    | none => ∅
    | some v => {v}

theorem exactLPVertices_iff (A : Matrix J D ℚ) (b : J → ℚ) (q : D → ℚ) :
    q∈exactLPVertices A b ↔ ∃ s, certifiedRationalVertex A b s=some q := by
  simp only [exactLPVertices,Finset.mem_biUnion,Finset.mem_powerset,Finset.subset_univ,true_and]
  apply exists_congr
  intro s
  cases certifiedRationalVertex A b s <;> simp [eq_comm]

theorem exactLPVertices_image (A : Matrix J D ℚ) (b : J → ℚ) :
    castVertex '' (exactLPVertices A b : Set (D → ℚ))=(rationalPolytope A b).extremePoints ℝ := by
  ext x
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨s,hs⟩ := (exactLPVertices_iff A b q).mp hq
    exact rationally_enumerated_point_is_extreme A b s q hs
  · intro hx
    obtain ⟨s,q,hq,rfl⟩ := (rational_vertex_enumeration_exact A b x).mp hx
    exact ⟨q,(exactLPVertices_iff A b q).mpr ⟨s,hq⟩,rfl⟩

def exactLPFeasibility (A : Matrix J D ℚ) (b : J → ℚ) : Bool :=
  decide (exactLPVertices A b).Nonempty

theorem exactLPFeasibility_iff (A : Matrix J D ℚ) (b : J → ℚ)
    (hc : IsCompact (rationalPolytope A b)) :
    exactLPFeasibility A b=true ↔ (rationalPolytope A b).Nonempty := by
  have hHull : convexHull ℝ (castVertex '' (exactLPVertices A b : Set (D → ℚ))) =
      rationalPolytope A b := by
    rw [exactLPVertices_image]
    exact halfspacePolytope_convexHull_vertices _ _ hc
  unfold exactLPFeasibility
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨q,hq⟩
    have hE : castVertex q ∈ (rationalPolytope A b).extremePoints ℝ := by
      rw [← exactLPVertices_image]
      exact ⟨q,hq,rfl⟩
    exact ⟨_,extremePoints_subset hE⟩
  · intro h
    by_contra! hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [he] at hHull
    simp [← hHull] at h

theorem exactLPLinearMax_at_rationalVertex (A : Matrix J D ℚ) (b : J → ℚ)
    (hc : IsCompact (rationalPolytope A b)) (hne : (rationalPolytope A b).Nonempty)
    (L : (D → ℝ) →ₗ[ℝ] ℝ) :
    ∃ q∈exactLPVertices A b, ∀ x∈rationalPolytope A b, L x≤L (castVertex q) := by
  classical
  have hHull : convexHull ℝ (castVertex '' (exactLPVertices A b : Set (D → ℚ))) =
      rationalPolytope A b := by
    rw [exactLPVertices_image]
    exact halfspacePolytope_convexHull_vertices _ _ hc
  have hne' : (exactLPVertices A b).Nonempty := by
    by_contra! H
    have he := Finset.not_nonempty_iff_eq_empty.mp H
    simp [he] at hHull
    simp [← hHull] at hne
  obtain ⟨q,hq,hmax⟩ := Finset.exists_max_image _ (fun z ↦ L (castVertex z)) hne'
  refine ⟨q,hq,fun x hx ↦ ?_⟩
  rw [← hHull] at hx
  have hconv : Convex ℝ {z | L z≤L (castVertex q)} := by
    intro z hz w hw s t hs ht hst
    change L (s • z + t • w)≤L (castVertex q)
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    calc
      _ ≤ s*L (castVertex q)+t*L (castVertex q) :=
        add_le_add (mul_le_mul_of_nonneg_left hz hs) (mul_le_mul_of_nonneg_left hw ht)
      _ = _ := by rw [← add_mul,hst,one_mul]
  apply (convexHull_min (fun z hz ↦ ?_) hconv) hx
  obtain ⟨r,hr,rfl⟩ := hz
  exact hmax r hr

#print axioms exactLPVertices_image
#print axioms exactLPFeasibility_iff
#print axioms exactLPLinearMax_at_rationalVertex
end JointPriorBiasPersuasion
