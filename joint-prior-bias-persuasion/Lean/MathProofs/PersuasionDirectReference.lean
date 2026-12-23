import MathProofs.PersuasionLikelihood
import MathProofs.PersuasionInnerStability
import Mathlib.Tactic

/-! Exact feasible strict reference matrices and perturbations of weak direct schemes. -/

open scoped BigOperators Topology
namespace JointPriorBiasPersuasion
open Set Filter
noncomputable section
variable {I A : Type*} [Fintype I] [Fintype A]

def strictlyWins (μ : I → ℝ) (α : ℝ) (u : A → I → ℝ) (a : A) (q : I → ℝ) : Prop :=
  ∀ b, b ≠ a → receiverLikelihoodScore μ q α u b < receiverLikelihoodScore μ q α u a

def weaklyWins (μ : I → ℝ) (α : ℝ) (u : A → I → ℝ) (a : A) (q : I → ℝ) : Prop :=
  ∀ b, receiverLikelihoodScore μ q α u b ≤ receiverLikelihoodScore μ q α u a

def DirectRows (x : A → I → ℝ) : Prop :=
  (∀ a i, 0 ≤ x a i) ∧ ∀ i, (∑ a, x a i) = 1

def columnTotal (q : I → ℝ) : ℝ := ∑ i, q i

def normalizedColumn (q : I → ℝ) : I → ℝ := fun i ↦ q i / columnTotal q

theorem likelihood_score_continuous (μ : I → ℝ) (α : ℝ) (u : A → I → ℝ) (a : A) :
    Continuous (fun q : I → ℝ ↦ receiverLikelihoodScore μ q α u a) := by
  unfold receiverLikelihoodScore
  exact continuous_finset_sum _ (fun i _ ↦ (continuous_const.mul (continuous_apply i)).mul continuous_const)

theorem likelihood_score_smul (μ q : I → ℝ) (α c : ℝ) (u : A → I → ℝ) (a : A) :
    receiverLikelihoodScore μ (c • q) α u a = c * receiverLikelihoodScore μ q α u a := by
  simpa using likelihood_score_affine μ q (fun _ ↦ 0) α c 0 u a

theorem strictlyWins_smul (μ q : I → ℝ) (α c : ℝ) (u : A → I → ℝ) (a : A)
    (hc : 0 < c) : strictlyWins μ α u a (c • q) ↔ strictlyWins μ α u a q := by
  unfold strictlyWins
  simp only [likelihood_score_smul, mul_lt_mul_left hc]

theorem strictlyWins_weaklyWins (μ : I → ℝ) (α : ℝ) (u : A → I → ℝ) (a : A) (q : I → ℝ)
    (h : strictlyWins μ α u a q) : weaklyWins μ α u a q := by
  intro b
  by_cases hc : b = a
  · simp [hc]
  · exact (h b hc).le

theorem strictlyWins_open (μ : I → ℝ) (α : ℝ) (u : A → I → ℝ) (a : A) :
    IsOpen {q : I → ℝ | strictlyWins μ α u a q ∧ ∀ i, 0 < q i} := by
  classical
  have h :
      {q : I → ℝ | strictlyWins μ α u a q ∧ ∀ i, 0 < q i} =
      (⋂ b : A, {q : I → ℝ | b = a ∨
        receiverLikelihoodScore μ q α u b < receiverLikelihoodScore μ q α u a}) ∩
      ⋂ i : I, {q : I → ℝ | 0 < q i} := by
    ext q
    simp only [mem_setOf_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨hs,hi⟩
      exact ⟨fun b ↦ by by_cases hb : b = a; exact Or.inl hb; exact Or.inr (hs b hb), hi⟩
    · rintro ⟨hs,hi⟩
      exact ⟨fun b hb ↦ (hs b).resolve_left hb, hi⟩
  rw [h]
  apply IsOpen.inter
  · apply isOpen_iInter_of_finite
    intro b
    by_cases hb : b = a
    · simpa [hb] using (isOpen_univ : IsOpen (Set.univ : Set (I → ℝ)))
    · simpa [hb] using isOpen_lt (likelihood_score_continuous μ α u b)
        (likelihood_score_continuous μ α u a)
  · exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)

theorem exists_strict_direct_reference (μ : I → ℝ) (α : ℝ) (u : A → I → ℝ) (a₀ : A)
    (hprior : strictlyWins μ α u a₀ (fun _ ↦ 1))
    (hw : ∀ a, a ≠ a₀ → ∃ q : I → ℝ, (∀ i, 0 < q i) ∧ strictlyWins μ α u a q) :
    ∃ y : A → I → ℝ, DirectRows y ∧ (∀ a i, 0 < y a i) ∧
      ∀ a, strictlyWins μ α u a (y a) := by
  classical
  have hall : ∀ a, ∃ q : I → ℝ, (∀ i, 0 < q i) ∧ strictlyWins μ α u a q := by
    intro a
    by_cases ha : a = a₀
    · subst a
      exact ⟨_, fun _ ↦ zero_lt_one, hprior⟩
    · exact hw a ha
  choose w hwpos hwin using hall
  let z (e : ℝ) (i : I) : ℝ := 1-e*(∑ a ∈ Finset.univ.erase a₀, w a i)
  have hz : Continuous z := continuous_pi fun i ↦ continuous_const.sub (continuous_id.mul continuous_const)
  have hop := strictlyWins_open μ α u a₀
  have hzero : z 0 ∈ {q : I → ℝ | strictlyWins μ α u a₀ q ∧ ∀ i, 0 < q i} := by
    have h : z 0 = (fun _ ↦ (1:ℝ)) := by funext i; simp [z]
    rw [h]
    exact ⟨hprior,fun _ ↦ zero_lt_one⟩
  have hopen := hop.preimage hz
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  let e : ℝ := r/2
  have he : 0 < e := by dsimp [e]; linarith
  have hball' : e ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos he]
    dsimp [e]
    linarith
  have hy₀ : strictlyWins μ α u a₀ (z e) ∧ ∀ i, 0 < z e i := hball hball'
  let y (a : A) : I → ℝ := if a = a₀ then z e else e • w a
  have hyp (a : A) (i : I) : 0 < y a i := by
    unfold y
    split_ifs
    · exact hy₀.2 i
    · exact mul_pos he (hwpos a i)
  refine ⟨y,⟨fun a i ↦ (hyp a i).le,?_⟩,hyp,?_⟩
  · intro i
    rw [← Finset.sum_erase_add Finset.univ (fun a ↦ y a i) (Finset.mem_univ a₀)]
    have hchange : (∑ a ∈ Finset.univ.erase a₀, y a i) =
        ∑ a ∈ Finset.univ.erase a₀, e * w a i := by
      apply Finset.sum_congr rfl
      intro a ha
      simp [y,(Finset.mem_erase.mp ha).1]
    rw [hchange, ← Finset.mul_sum]
    simp only [y, ↓reduceIte, z]
    ring
  · intro a
    by_cases ha : a = a₀
    · subst a
      simpa [y] using hy₀.1
    · simp only [y, if_neg ha]
      exact (strictlyWins_smul μ (w a) α e u a he).2 (hwin a)

theorem strict_direct_mix {x y : A → I → ℝ} (μ : I → ℝ) (α e : ℝ) (u : A → I → ℝ)
    (hx : DirectRows x) (hy : DirectRows y)
    (hxp : ∀ a, weaklyWins μ α u a (x a))
    (hyp : ∀ a i, 0 < y a i) (hyw : ∀ a, strictlyWins μ α u a (y a))
    (hl : 0 < e) (hl' : e ≤ 1) :
    let z := fun a ↦ (1-e) • x a + e • y a
    DirectRows z ∧ (∀ a i, 0 < z a i) ∧ ∀ a, strictlyWins μ α u a (z a) := by
  intro z
  have hh : 0 ≤ 1-e := sub_nonneg.mpr hl'
  have hpos (a : A) (i : I) : 0 < z a i :=
    add_pos_of_nonneg_of_pos (mul_nonneg hh (hx.1 a i)) (mul_pos hl (hyp a i))
  refine ⟨⟨fun a i ↦ (hpos a i).le,?_⟩,hpos,?_⟩
  · intro i
    change (∑ a, ((1-e)*x a i + e*y a i)) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,hx.2,hy.2]
    ring
  · intro a b hb
    change receiverLikelihoodScore μ ((1-e) • x a + e • y a) α u b <
      receiverLikelihoodScore μ ((1-e) • x a + e • y a) α u a
    rw [likelihood_score_affine, likelihood_score_affine]
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hxp a b) hh)
      (mul_lt_mul_of_pos_left (hyw a b hb) hl)

#print axioms exists_strict_direct_reference
#print axioms strict_direct_mix

end
end JointPriorBiasPersuasion
