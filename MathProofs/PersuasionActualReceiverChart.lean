import MathProofs.PersuasionActualTemplateSearch
import MathProofs.PersuasionCertifiedBatchAccuracy
import MathProofs.PersuasionRelevantRestriction

/-! Identify the certified polytopes with the receiver's true reachable
likelihood cells. The action domain here is the relevant-action
subsystem. Every comparison is a genuine affine score difference on
the likelihood simplex. -/
namespace JointPriorBiasPersuasion
open Set MeasureTheory Matrix
open scoped BigOperators
noncomputable section
variable {d : ℕ} {A : Type*} [Fintype A] [DecidableEq A]

abbrev ReceiverComparison (a : A) := {b : A // b≠a}

def receiverChartScores (μ : Fin (d+1) → ℝ) (α : ℝ)
    (u : A → Fin (d+1) → ℝ) (a : A) : (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
  affineCoordinateScore (likelihoodWeights μ α u a)

def receiverChartComparison (μ : Fin (d+1) → ℝ) (α : ℝ)
    (u : A → Fin (d+1) → ℝ) (a : A) (b : ReceiverComparison a) :
    (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
  receiverChartScores μ α u a - receiverChartScores μ α u b.val

theorem receiverChartComparison_apply (μ : Fin (d+1) → ℝ) (α : ℝ)
    (u : A → Fin (d+1) → ℝ) (a : A) (b : ReceiverComparison a) (x : Fin d → ℝ) :
    receiverChartComparison μ α u a b x=
      receiverLikelihoodScore μ (liftLikelihoodCoordinates x) α u a -
        receiverLikelihoodScore μ (liftLikelihoodCoordinates x) α u b.val := by
  change receiverChartScores μ α u a x-receiverChartScores μ α u b.val x=_
  simp only [receiverChartScores,affineCoordinateScore_eq,likelihoodScore_eq_weighted_sum]

def trueChartCell (μ : Fin (d+1) → ℝ) (α : ℝ)
    (u : A → Fin (d+1) → ℝ) (a : A) : Set (Fin d → ℝ) :=
  keepAffineComparisons (coordinateSimplex d) (receiverChartComparison μ α u a) Finset.univ

theorem trueChartCell_eq_weakAffineCell (μ : Fin (d+1) → ℝ) (α : ℝ)
    (u : A → Fin (d+1) → ℝ) (a : A) :
    trueChartCell μ α u a=weakAffineCell (coordinateSimplex d) (receiverChartScores μ α u) a := by
  ext x
  change (x∈coordinateSimplex d ∧ ∀ b∈(Finset.univ:Finset (ReceiverComparison a)),0≤receiverChartComparison μ α u a b x) ↔
    (x∈coordinateSimplex d ∧ ∀ b,receiverChartScores μ α u b x≤receiverChartScores μ α u a x)
  apply and_congr_right
  intro _
  constructor
  · intro h b
    by_cases hb : b=a
    · simp [hb]
    · exact sub_nonneg.mp (h ⟨b,hb⟩ (Finset.mem_univ _))
  · exact fun h b _ ↦ sub_nonneg.mpr (h b.val)

theorem trueChartCell_iff (μ : Fin (d+1) → ℝ) (α : ℝ)
    (u : A → Fin (d+1) → ℝ) (a : A) (x : Fin d → ℝ) :
    x∈trueChartCell μ α u a ↔ liftLikelihoodCoordinates x∈weakCell μ α u a := by
  rw [trueChartCell_eq_weakAffineCell]
  exact chart_weakCell_iff μ α u a x

theorem trueChartCell_convex (μ : Fin (d+1) → ℝ) (α : ℝ)
    (u : A → Fin (d+1) → ℝ) (a : A) : Convex ℝ (trueChartCell μ α u a) := by
  unfold trueChartCell
  intro x hx y hy p q hp hq hpq
  refine ⟨coordinateSimplex_convex d hx.1 hy.1 hp hq hpq,fun b hb ↦ ?_⟩
  have he : p • x+q • y=(1-q) • x+q • y := by rw [show p=1-q by linarith]
  rw [he,affine_interpolation]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr (by linarith)) (hx.2 b hb)) (mul_nonneg hq (hy.2 b hb))

theorem trueChartCell_closed (μ : Fin (d+1) → ℝ) (α : ℝ)
    (u : A → Fin (d+1) → ℝ) (a : A) : IsClosed (trueChartCell μ α u a) := by
  have h : trueChartCell μ α u a=coordinateSimplex d ∩
      ⋂ b : ReceiverComparison a,{x | 0≤receiverChartComparison μ α u a b x} := by
    ext x
    simp [trueChartCell,keepAffineComparisons]
  rw [h]
  exact (coordinateSimplex_isCompact d).isClosed.inter (isClosed_iInter fun b ↦
    isClosed_le continuous_const ((AffineMap.continuous_linear_iff).mp
      (receiverChartComparison μ α u a b).linear.continuous_of_finiteDimensional))

def realChartProbe (x : Fin d → ℝ) : NormalizedProbe (Fin (d+1)) := by
  classical
  exact if h : x∈coordinateSimplex d then ⟨liftLikelihoodCoordinates x,(lift_mem_likelihoodSimplex_iff x).mpr
    h⟩ else chartProbe 0

theorem realChartProbe_val (x : Fin d → ℝ) (hx : x∈coordinateSimplex d) :
    (realChartProbe x).val=liftLikelihoodCoordinates x := by simp [realChartProbe,hx]

theorem realChartProbe_cast (q : Fin d → ℚ) : realChartProbe (ratVector q)=chartProbe q := by
  by_cases h : ratVector q∈coordinateSimplex d
  · exact Subtype.ext ((realChartProbe_val _ h).trans (chartProbe_on_domain q h).symm)
  · have h' : ¬validRationalChart q := fun H ↦ h ((validRationalChart_iff q).mp H)
    have hc : (chartProbe q).val=liftLikelihoodCoordinates 0 := by simp [chartProbe,h']
    simp only [realChartProbe,dif_neg h]
    apply Subtype.ext
    rw [hc,chartProbe_on_domain 0 (by
      refine ⟨fun i ↦ by simp [ratVector],?_⟩
      simp [ratVector])]
    have hz : ratVector (0:Fin d→ℚ)=(0:Fin d→ℝ) := by
      funext i
      change ((0:ℚ):ℝ)=0
      norm_num
    rw [hz]

def realizesWeakBest (μ : Fin (d+1) → ℝ) (α : ℝ) (u : A → Fin (d+1) → ℝ)
    (label : NormalizedProbe (Fin (d+1)) → A) : Prop :=
  ∀ q, weaklyWins μ α u (label q) q.val

theorem realChartLabel_sound (μ : Fin (d+1) → ℝ) (α : ℝ) (u : A → Fin (d+1) → ℝ)
    (label : NormalizedProbe (Fin (d+1)) → A) (hl : realizesWeakBest μ α u label)
    (x : Fin d → ℝ) (hx : x∈coordinateSimplex d) :
    x∈trueChartCell μ α u (label (realChartProbe x)) := by
  rw [trueChartCell_iff]
  exact ⟨(lift_mem_likelihoodSimplex_iff x).mpr hx,by
    have H := hl (realChartProbe x)
    rwa [realChartProbe_val x hx] at H⟩

theorem realChartLabel_strict (μ : Fin (d+1) → ℝ) (α : ℝ) (u : A → Fin (d+1) → ℝ)
    (label : NormalizedProbe (Fin (d+1)) → A) (hl : realizesWeakBest μ α u label)
    (a : A) (x : Fin d → ℝ) (hx : x∈coordinateSimplex d)
    (hw : ∀ b,0<receiverChartComparison μ α u a b x) : label (realChartProbe x)=a := by
  by_contra h
  have hlt := hw ⟨_,h⟩
  rw [receiverChartComparison_apply] at hlt
  have hge := hl (realChartProbe x) a
  rw [realChartProbe_val x hx] at hge
  linarith

theorem trueChartCell_cover (μ : Fin (d+1) → ℝ) (α : ℝ) (u : A → Fin (d+1) → ℝ)
    (label : NormalizedProbe (Fin (d+1)) → A) (hl : realizesWeakBest μ α u label) :
    coordinateSimplex d=⋃ a∈(Finset.univ:Finset A),trueChartCell μ α u a := by
  ext x
  simp only [Finset.mem_univ,mem_iUnion,exists_prop,true_and]
  exact ⟨fun hx ↦ ⟨_,realChartLabel_sound μ α u label hl x hx⟩,fun ⟨a,ha⟩ ↦ ha.1⟩

theorem trueChartCell_strict_seed (μ : Fin (d+1) → ℝ) (α : ℝ) (u : A → Fin (d+1) → ℝ)
    (a : A) (h : ∃ q∈likelihoodSimplex (Fin (d+1)),strictlyWins μ α u a q) :
    ∃ p : Fin d → ℚ, rationalOpenChart p ∧
      (∀ b,0<receiverChartComparison μ α u a b (ratVector p)) := by
  obtain ⟨q,hq,hw⟩ := h
  obtain ⟨p,hp,hs⟩ := chart_rational_strict_seed μ α u a q hq hw
  exact ⟨p,(rationalOpenChart_iff p).mpr hp,fun b ↦ by
    rw [receiverChartComparison_apply]
    exact sub_pos.mpr (hs b.val b.prop)⟩

theorem trueChartCell_interior_of_seed (μ : Fin (d+1) → ℝ) (α : ℝ) (u : A → Fin (d+1) → ℝ)
    (a : A) (p : Fin d → ℚ) (hp : rationalOpenChart p)
    (hw : ∀ b,0<receiverChartComparison μ α u a b (ratVector p)) :
    ratVector p∈interior (trueChartCell μ α u a) := by
  let U := openCoordinateSimplex d ∩
    ⋂ b : ReceiverComparison a,{x | 0<receiverChartComparison μ α u a b x}
  have hU : IsOpen U := (openCoordinateSimplex_isOpen d).inter
    (isOpen_iInter_of_finite fun b ↦ isOpen_lt continuous_const
      ((AffineMap.continuous_linear_iff).mp (receiverChartComparison μ α u a b).linear.continuous_of_finiteDimensional))
  have hSub : U⊆trueChartCell μ α u a := by
    rintro x ⟨hx,hx'⟩
    exact ⟨openChart_subset_closed d hx,fun b _ ↦ (mem_iInter.mp hx' b).le⟩
  exact interior_maximal hSub hU
    ⟨(rationalOpenChart_iff p).mp hp,mem_iInter.mpr hw⟩

theorem trueChartCell_pairwise_aeDisjoint (μ : Fin (d+1) → ℝ) (α : ℝ)
    (u : A → Fin (d+1) → ℝ)
    (hstrict : ∀ a, ∃ q∈likelihoodSimplex (Fin (d+1)),strictlyWins μ α u a q) :
    Set.Pairwise (↑(Finset.univ:Finset A):Set A) (fun a b ↦ AEDisjoint volume (trueChartCell μ α u a) (trueChartCell μ α u b)) := by
  simp_rw [trueChartCell_eq_weakAffineCell]
  apply affine_cells_pairwise_ae_disjoint
  intro a _
  obtain ⟨p,_,hp⟩ := trueChartCell_strict_seed μ α u a (hstrict a)
  exact ⟨ratVector p,fun b _ hne ↦ sub_pos.mp (hp ⟨b,hne.symm⟩)⟩

#print axioms trueChartCell_iff
#print axioms realChartLabel_strict
#print axioms trueChartCell_cover
#print axioms trueChartCell_pairwise_aeDisjoint
end
end JointPriorBiasPersuasion
