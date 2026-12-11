import MathProofs.PersuasionColumnStability
import Mathlib.Topology.Algebra.Order.Archimedean

/-! Rational strictly winning interior seeds, including when a known strict
witness initially lies on a simplex boundary. -/
open scoped BigOperators
namespace JointPriorBiasPersuasion
open Set Metric
noncomputable section
variable {I A : Type*} [Fintype I] [Fintype A]

theorem strictlyWins_only_open (μ : I → ℝ) (α : ℝ) (u : A → I → ℝ) (a : A) :
    IsOpen {q : I → ℝ | strictlyWins μ α u a q} := by
  classical
  have h :
      {q : I → ℝ | strictlyWins μ α u a q} =
      ⋂ b : A, {q : I → ℝ | b = a ∨
        receiverLikelihoodScore μ q α u b < receiverLikelihoodScore μ q α u a} := by
    ext q
    simp only [mem_setOf_eq, mem_iInter]
    unfold strictlyWins
    apply forall_congr'
    intro b
    by_cases hb : b = a <;> simp [hb]
  rw [h]
  apply isOpen_iInter_of_finite
  intro b
  by_cases hb : b = a
  · simp [hb]
  · simpa [hb] using isOpen_lt (likelihood_score_continuous μ α u b)
        (likelihood_score_continuous μ α u a)

theorem exists_rational_positive_strict_seed [Nonempty I]
    (μ : I → ℝ) (α : ℝ) (u : A → I → ℝ) (a : A)
    (q : I → ℝ) (hn : ∀ i, 0 ≤ q i) (hw : strictlyWins μ α u a q) :
    ∃ p : I → ℚ, (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧
      strictlyWins μ α u a (fun i ↦ (p i : ℝ)) := by
  let f (e : ℝ) : I → ℝ := fun i ↦ q i + e
  have hf : Continuous f := continuous_pi fun _ ↦ continuous_const.add continuous_id
  have h₀ : 0 ∈ f ⁻¹' {v : I → ℝ | strictlyWins μ α u a v} := by
    change strictlyWins μ α u a (f 0)
    simpa [f] using hw
  obtain ⟨r,hr,hrb⟩ :=
    Metric.isOpen_iff.mp ((strictlyWins_only_open μ α u a).preimage hf) 0 h₀
  let e := r/2
  have he : 0 < e := by dsimp [e]; linarith
  have heb : e ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos he]
    dsimp [e]
    linarith
  have hd : DenseRange (fun x : I → ℚ ↦ fun i ↦ (x i : ℝ)) :=
    DenseRange.piMap (fun _ : I ↦ Rat.denseRange_cast)
  obtain ⟨z,hz⟩ := hd.exists_mem_open (strictlyWins_open μ α u a)
    ⟨f e,hrb heb,fun i ↦ add_pos_of_nonneg_of_pos (hn i) he⟩
  have hzs : 0 < ∑ i, z i :=
    Finset.sum_pos (fun i _ ↦ Rat.cast_pos.mp (show (0:ℝ) < (z i:ℝ) from hz.2 i)) Finset.univ_nonempty
  let p (i : I) := z i / (∑ j, z j)
  refine ⟨p,fun i ↦ div_pos (Rat.cast_pos.mp (show (0:ℝ) < (z i:ℝ) from hz.2 i)) hzs, ?_, ?_⟩
  · unfold p
    rw [← Finset.sum_div,div_self hzs.ne']
  · have heq : (fun i ↦ (p i : ℝ)) =
        ((∑ j, z j : ℚ) : ℝ)⁻¹ • (fun i ↦ (z i : ℝ)) := by
      funext i
      simp [p,div_eq_mul_inv,mul_comm]
    rw [heq]
    have hs : (0:ℝ) < ((∑ j, z j : ℚ) : ℝ) := by exact_mod_cast hzs
    exact (strictlyWins_smul μ _ α _ u a (inv_pos.mpr hs)).2 hz.1

theorem prior_score_is_sum (μ : I → ℝ) (α : ℝ) (u : A → I → ℝ) (a : A)
    (hμ : (∑ i, μ i) = 1) :
    receiverLikelihoodScore μ (fun _ ↦ 1) α u a = ∑ i, μ i*u a i := by
  let k := ∑ i, μ i * u a i
  change (∑ i, μ i*1*(α*u a i+(1-α)*k)) = k
  calc
    _ = ∑ i, (α*(μ i*u a i)+μ i*((1-α)*k)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = k := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hμ]
      change α*k+1*((1-α)*k)=k
      ring

theorem exists_implementable_reference_from_relevant [Nonempty I]
    (μ : I → ℝ) (α : ℝ) (u : A → I → ℝ) (a₀ : A)
    (hμ : (∑ i, μ i) = 1)
    (hprior : ∀ b, b ≠ a₀ → (∑ i, μ i*u b i) < ∑ i, μ i*u a₀ i)
    (hRelevant : ∀ a, a ≠ a₀ → ∃ q ∈ likelihoodSimplex I, strictlyWins μ α u a q) :
    ∃ y : A → I → ℝ, DirectRows y ∧ (∀ a i, 0 < y a i) ∧
      ∀ a, strictlyWins μ α u a (y a) := by
  apply exists_strict_direct_reference μ α u a₀
  · intro b hb
    simpa only [prior_score_is_sum μ α u b hμ, prior_score_is_sum μ α u a₀ hμ] using hprior b hb
  · intro a ha
    obtain ⟨q,hq,hw⟩ := hRelevant a ha
    obtain ⟨p,hp,_,hs⟩ := exists_rational_positive_strict_seed μ α u a q hq.1 hw
    exact ⟨fun i ↦ (p i:ℝ), fun i ↦ by change (0:ℝ) < (p i:ℝ); exact Rat.cast_pos.mpr (hp i), hs⟩

#print axioms exists_rational_positive_strict_seed
#print axioms exists_implementable_reference_from_relevant

end
end JointPriorBiasPersuasion
