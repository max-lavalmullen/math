import MathProofs.PersuasionWeakDirectOracle
import MathProofs.PersuasionPolytopeVertexBound

/-! Literal linear rows for the weak direct LP. They give the finite
true vertices required by the exploitation argument, without assuming
a vertex representation of the feasible set. -/
namespace JointPriorBiasPersuasion
open Set
open scoped BigOperators
noncomputable section

variable {I A : Type*} [Fintype I] [Fintype A]

abbrev DirectRowIndex (I A : Type*) := ((A × I) ⊕ (I ⊕ I)) ⊕ (A × A)

def matrixEntry (a : A) (i : I) : (A → I → ℝ) →ₗ[ℝ] ℝ where
  toFun x := x a i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def matrixRowSum (i : I) : (A → I → ℝ) →ₗ[ℝ] ℝ :=
  ∑ a,matrixEntry a i

def matrixScoreRow (μ : I → ℝ) (α : ℝ) (u : A → I → ℝ) (b a : A) :
    (A → I → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, likelihoodWeights μ α u b i • matrixEntry a i

@[simp] theorem matrixRowSum_apply (x : A → I → ℝ) (i : I) :
    matrixRowSum i x=∑ a,x a i := by simp [matrixRowSum,matrixEntry,LinearMap.sum_apply]

@[simp] theorem matrixScoreRow_apply (μ : I → ℝ) (α : ℝ) (u : A → I → ℝ) (b a : A)
    (x : A → I → ℝ) :
    matrixScoreRow μ α u b a x=receiverLikelihoodScore μ (x a) α u b := by
  rw [likelihoodScore_eq_weighted_sum]
  simp [matrixScoreRow,matrixEntry,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

def directLPRow (μ : I → ℝ) (α : ℝ) (u : A → I → ℝ) :
    DirectRowIndex I A → (A → I → ℝ) →ₗ[ℝ] ℝ
  | .inl (.inl (a,i)) => -matrixEntry a i
  | .inl (.inr (.inl i)) => matrixRowSum i
  | .inl (.inr (.inr i)) => -matrixRowSum i
  | .inr (a,b) => matrixScoreRow μ α u b a-matrixScoreRow μ α u a a

def directLPBound : DirectRowIndex I A → ℝ
  | .inl (.inr (.inl _)) => 1
  | .inl (.inr (.inr _)) => -1
  | _ => 0

theorem weakDirectSet_exact_rows (μ : I → ℝ) (α : ℝ) (u : A → I → ℝ) :
    weakDirectSet μ α u=finiteHalfspacePolytope (directLPRow μ α u) directLPBound := by
  ext x
  constructor
  · intro h j
    change directLPRow μ α u j x≤directLPBound j
    rcases j with ((⟨a,i⟩|(i|i))|⟨a,b⟩)
    · simpa [directLPRow,directLPBound,matrixEntry] using h.1.1 a i
    · simpa [directLPRow,directLPBound] using (h.1.2 i).le
    · simpa [directLPRow,directLPBound] using (h.1.2 i).ge
    · simpa [directLPRow,directLPBound] using h.2 a b
  · intro h
    change ∀ j : DirectRowIndex I A, directLPRow μ α u j x≤directLPBound j at h
    refine ⟨⟨fun a i ↦ ?_,fun i ↦ ?_⟩,fun a b ↦ ?_⟩
    · simpa [directLPRow,directLPBound,matrixEntry] using h (.inl (.inl (a,i)))
    · exact le_antisymm (by simpa [directLPRow,directLPBound] using h (.inl (.inr (.inl i))))
        (by simpa [directLPRow,directLPBound] using h (.inl (.inr (.inr i))))
    · simpa [directLPRow,directLPBound] using h (.inr (a,b))

theorem weakDirectSet_finite_vertices (μ : I → ℝ) (α : ℝ) (u : A → I → ℝ) :
    ((weakDirectSet μ α u).extremePoints ℝ).Finite := by
  rw [weakDirectSet_exact_rows]
  letI := (finiteHalfspacePolytope_vertex_count (directLPRow μ α u) directLPBound).1
  exact Set.toFinite _

theorem weakDirectSet_convexHull_vertices (μ : I → ℝ) (α : ℝ) (u : A → I → ℝ) :
    convexHull ℝ ((weakDirectSet μ α u).extremePoints ℝ)=weakDirectSet μ α u := by
  have hc := weakDirectSet_compact μ α u
  rw [weakDirectSet_exact_rows] at hc ⊢
  exact halfspacePolytope_convexHull_vertices _ _ hc

theorem weakDirectSet_has_vertex_weights (μ : I → ℝ) (α : ℝ) (u : A → I → ℝ)
    {x : A → I → ℝ} (hx : x∈weakDirectSet μ α u) :
    ∃ V : Finset (A → I → ℝ), ↑V=(weakDirectSet μ α u).extremePoints ℝ ∧
      ∃ w : (A → I → ℝ) → ℝ, (∀ v∈V, 0≤w v) ∧ (∑ v∈V,w v)=1 ∧
        x=∑ v∈V,w v • v := by
  classical
  let V := (weakDirectSet_finite_vertices μ α u).toFinset
  have hV : (↑V : Set (A → I → ℝ))=(weakDirectSet μ α u).extremePoints ℝ := by simp [V]
  refine ⟨V,hV,?_⟩
  have H : x∈convexHull ℝ (↑V : Set (A → I → ℝ)) := by
    rwa [hV,weakDirectSet_convexHull_vertices]
  rw [Finset.convexHull_eq,Set.mem_setOf_eq] at H
  obtain ⟨w,hw,h₁,hxw⟩ := H
  refine ⟨w,hw,h₁,?_⟩
  rw [V.centerMass_eq_of_sum_1 id h₁] at hxw
  exact hxw.symm

#print axioms weakDirectSet_exact_rows
#print axioms weakDirectSet_convexHull_vertices
#print axioms weakDirectSet_has_vertex_weights

end
end JointPriorBiasPersuasion
