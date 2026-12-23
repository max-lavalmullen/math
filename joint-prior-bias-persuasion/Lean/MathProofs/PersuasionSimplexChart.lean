import MathProofs.PersuasionRationalSeeds
import MathProofs.PersuasionVolumeCertificate
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-! The actual likelihood simplex and receiver scores in a rational affine
chart of dimension n-1. This is an exact change of coordinates, not a
larger domain of effective posteriors. -/
namespace JointPriorBiasPersuasion
open Set
open scoped BigOperators
noncomputable section

def coordinateSimplex (d : ℕ) : Set (Fin d → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

def openCoordinateSimplex (d : ℕ) : Set (Fin d → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∑ i, x i < 1}

def forgetLikelihoodCoordinate {d : ℕ} (q : Fin (d+1) → ℝ) (i : Fin d) : ℝ :=
  q i.succ

def liftLikelihoodCoordinates {d : ℕ} (x : Fin d → ℝ) : Fin (d+1) → ℝ :=
  Fin.cases (1-∑ i,x i) x

@[simp] theorem liftLikelihoodCoordinates_zero {d : ℕ} (x : Fin d → ℝ) :
    liftLikelihoodCoordinates x 0 = 1-∑ i,x i := by
  simp [liftLikelihoodCoordinates]

@[simp] theorem liftLikelihoodCoordinates_succ {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    liftLikelihoodCoordinates x i.succ=x i := by simp [liftLikelihoodCoordinates]

theorem liftLikelihoodCoordinates_sum {d : ℕ} (x : Fin d → ℝ) :
    ∑ i,liftLikelihoodCoordinates x i=1 := by
  rw [Fin.sum_univ_succ]
  simp

@[simp] theorem forget_lift_likelihood {d : ℕ} (x : Fin d → ℝ) :
    forgetLikelihoodCoordinate (liftLikelihoodCoordinates x)=x := by
  funext i; simp [forgetLikelihoodCoordinate]

theorem lift_forget_likelihood {d : ℕ} (q : Fin (d+1) → ℝ) (hq : ∑ i,q i=1) :
    liftLikelihoodCoordinates (forgetLikelihoodCoordinate q)=q := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp only [liftLikelihoodCoordinates_zero,forgetLikelihoodCoordinate]
    rw [Fin.sum_univ_succ] at hq
    linarith
  · intro j
    simp [forgetLikelihoodCoordinate]

@[simp] theorem lift_mem_likelihoodSimplex_iff {d : ℕ} (x : Fin d → ℝ) :
    liftLikelihoodCoordinates x ∈ likelihoodSimplex (Fin (d+1)) ↔ x ∈ coordinateSimplex d := by
  constructor
  · intro h
    refine ⟨fun i ↦ by simpa using h.1 i.succ,?_⟩
    have hz := h.1 0
    rw [liftLikelihoodCoordinates_zero] at hz
    linarith
  · intro h
    refine ⟨fun j ↦ ?_,liftLikelihoodCoordinates_sum x⟩
    refine Fin.cases ?_ ?_ j
    · simpa only [liftLikelihoodCoordinates_zero] using sub_nonneg.mpr h.2
    · intro i
      simpa only [liftLikelihoodCoordinates_succ] using h.1 i

theorem openCoordinateSimplex_isOpen (d : ℕ) : IsOpen (openCoordinateSimplex d) := by
  have h : openCoordinateSimplex d =
      (⋂ i:Fin d, {x : Fin d → ℝ | 0 < x i}) ∩ {x | (∑ i, x i)<1} := by
    ext x
    simp [openCoordinateSimplex]
  rw [h]
  refine (isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)).inter ?_
  exact isOpen_lt (continuous_finset_sum _ (fun i _ ↦ continuous_apply i)) continuous_const

theorem lift_strictly_positive_iff {d : ℕ} (x : Fin d → ℝ) :
    (∀ i, 0 < liftLikelihoodCoordinates x i) ↔ x ∈ openCoordinateSimplex d := by
  constructor
  · intro h
    refine ⟨fun i ↦ by simpa using h i.succ,?_⟩
    exact sub_pos.mp (by simpa using h 0)
  · intro h i
    refine Fin.cases ?_ ?_ i
    · simpa only [liftLikelihoodCoordinates_zero] using sub_pos.mpr h.2
    · intro j
      simpa only [liftLikelihoodCoordinates_succ] using h.1 j

def likelihoodWeights {I A : Type*} [Fintype I] (μ : I → ℝ) (α : ℝ)
    (u : A → I → ℝ) (a : A) (i : I) : ℝ :=
  μ i*(α*u a i+(1-α)*∑ j, μ j*u a j)

theorem likelihoodScore_eq_weighted_sum {I A : Type*} [Fintype I] (μ q : I → ℝ) (α : ℝ)
    (u : A → I → ℝ) (a : A) :
    receiverLikelihoodScore μ q α u a = ∑ i,likelihoodWeights μ α u a i*q i := by
  unfold receiverLikelihoodScore likelihoodWeights
  apply Finset.sum_congr rfl
  intro i _
  ring

def linearCoordinateScore {d : ℕ} (w : Fin (d+1) → ℝ) : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i,(w i.succ-w 0)*x i
  map_add' x y := by
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

def affineCoordinateScore {d : ℕ} (w : Fin (d+1) → ℝ) : (Fin d → ℝ) →ᵃ[ℝ] ℝ where
  toFun x := w 0+linearCoordinateScore w x
  linear := linearCoordinateScore w
  map_vadd' p v := by
    change w 0+linearCoordinateScore w (v+p) = linearCoordinateScore w v+(w 0+linearCoordinateScore w p)
    rw [map_add]
    ring

theorem affineCoordinateScore_eq {d : ℕ} (w : Fin (d+1) → ℝ) (x : Fin d → ℝ) :
    affineCoordinateScore w x = ∑ i, w i*liftLikelihoodCoordinates x i := by
  rw [Fin.sum_univ_succ]
  simp only [liftLikelihoodCoordinates_zero,liftLikelihoodCoordinates_succ]
  change w 0+(∑ i,(w i.succ-w 0)*x i) = w 0*(1-∑ i,x i)+∑ i,w i.succ*x i
  simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

theorem chart_weakCell_iff {A : Type*} {d : ℕ} (μ : Fin (d+1) → ℝ)
    (α : ℝ) (u : A → Fin (d+1) → ℝ) (a : A) (x : Fin d → ℝ) :
    x ∈ weakAffineCell (coordinateSimplex d) (fun b ↦ affineCoordinateScore (likelihoodWeights μ α u b)) a ↔
    liftLikelihoodCoordinates x ∈ weakCell μ α u a := by
  simp only [weakAffineCell,weakCell,mem_setOf_eq,lift_mem_likelihoodSimplex_iff,
    affineCoordinateScore_eq,likelihoodScore_eq_weighted_sum]

theorem chart_rational_strict_seed {A : Type*} [Fintype A] {d : ℕ}
    (μ : Fin (d+1) → ℝ) (α : ℝ) (u : A → Fin (d+1) → ℝ) (a : A)
    (q : Fin (d+1) → ℝ) (hq : q ∈ likelihoodSimplex (Fin (d+1)))
    (hw : strictlyWins μ α u a q) :
    ∃ r : Fin d → ℚ, (fun i ↦ (r i:ℝ)) ∈ openCoordinateSimplex d ∧
      strictlyWins μ α u a (liftLikelihoodCoordinates (fun i ↦ (r i:ℝ))) := by
  obtain ⟨p,hp,hp1,hwin⟩ := exists_rational_positive_strict_seed μ α u a q hq.1 hw
  let r : Fin d → ℚ := fun i ↦ p i.succ
  have hpR : (∑ i, (p i:ℝ))=1 := by exact_mod_cast hp1
  have hLift : liftLikelihoodCoordinates (fun i ↦ (r i:ℝ)) = fun i ↦ (p i:ℝ) :=
    lift_forget_likelihood _ hpR
  refine ⟨r, (lift_strictly_positive_iff _).mp ?_,?_⟩
  · rw [hLift]
    exact fun i ↦ Rat.cast_pos.mpr (hp i)
  · rwa [hLift]

#print axioms lift_mem_likelihoodSimplex_iff
#print axioms openCoordinateSimplex_isOpen
#print axioms affineCoordinateScore_eq
#print axioms chart_weakCell_iff
#print axioms chart_rational_strict_seed

end
end JointPriorBiasPersuasion
