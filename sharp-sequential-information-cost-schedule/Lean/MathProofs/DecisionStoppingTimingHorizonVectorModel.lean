import MathProofs.DecisionStoppingTimingHorizonPayoff
import MathProofs.DecisionStoppingTimingHorizonVector
namespace DecisionStoppingTiming.Horizon
open Finset DecisionStoppingTiming.General
noncomputable section
universe u
variable {X:Type u} [Fintype X]

theorem actual_robust_cost_vector_bound (a₀ a₁:ℕ→X→ℝ) (p₀ p₁:ℝ)
    (A₀:∀ k x,0≤a₀ k x) (A₁:∀ k x,0≤a₁ k x)
    (E₀:∀ k,mass (a₀ k)=p₀) (E₁:∀ k,mass (a₁ k)=p₁) (T:p₀+p₁=1)
    (n:ℕ) (c:ℕ→ℝ) (D:∀ k,0≤c k) (D0:c 0=0)
    (DM:∀ k,c k≤c (k+1)) (b:ℝ)
    (B:∀ k,bayes (a₀ k) (a₁ k)-c k≤b):
    ∃ j₀ j₁:∀ k,History X k→ℝ,
      j₀ 0=a₀ 0 ∧ j₁ 0=a₁ 0 ∧
      (∀ k,Joint (j₀ k) (a₀ (k+1)) (fun x y=>j₀ (k+1) (x,y))) ∧
      (∀ k,Joint (j₁ k) (a₁ (k+1)) (fun x y=>j₁ (k+1) (x,y))) ∧
      ∀ (w act:∀ k,History X k→ℝ), (∀ k x,0≤w k x) → (∀ k x,stopped w k x≤1) →
        (∀ x,stopped w n x=1) → (∀ k x,0≤act k x ∧ act k x≤1) →
        netReward j₀ j₁ w act c n-b≤costVectorBound (fun k=>2*c k) n/2:=by
  obtain ⟨j₀,j₁,I₀,I₁,J₀,J₁,H₀,H₁,M₀,M₁,V⟩:=coherent_family a₀ a₁ p₀ p₁ A₀ A₁ E₀ E₁
  refine ⟨j₀,j₁,I₀,I₁,J₀,J₁,?_⟩
  intro w act W WS WF A
  have P:partialMass (stopProbability j₀ j₁ w) n=1:=by
    rw [stopped_probability_transport j₀ j₁ w a₀ a₁ J₀ J₁ n]
    simp only [WF,one_mul,sum_add_distrib]
    change mass (j₀ n)+mass (j₁ n)=1
    rw [M₀ n,M₁ n,T]
  have U:=normalized_total_upper j₀ j₁ w act W A n
  rw [P] at U
  have UB:=cost_vector_upper n (hitMass j₀ j₁ w) (stopProbability j₀ j₁ w) (fun k=>2*c k)
      (2*b-1) (fun k=>hit_nonneg_le_probability _ _ _ k (H₀ k) (H₁ k) (W k))
      (fun k=>mul_nonneg (by norm_num) (D k)) (by simp [D0])
      (fun k=>by dsimp;linarith only [DM k]) (by
        intro k
        apply (stopped_certainty_transport j₀ j₁ w W a₀ a₁ J₀ J₁ k).trans
        apply le_trans _ (show certainty (j₀ k) (j₁ k)≤2*b-1+2*c k from ?_)
        · unfold certainty
          apply sum_le_sum
          intro x _
          exact mul_le_of_le_one_left (abs_nonneg _) (WS k x)
        · rw [certainty_identity,M₀ k,M₁ k,T,V k]
          apply prefix_benchmark a₀ a₁ (fun k=>2*c k) (2*b-1) (fun k=>by dsimp;linarith only [DM k])
          intro i;linarith only [B i])
  have EC:(∑ k ∈ range (n+1),2*c k*stopProbability j₀ j₁ w k)=
      2*∑ k ∈ range (n+1),c k*stopProbability j₀ j₁ w k:=by
    simp_rw [mul_assoc,mul_sum]
  rw [EC] at UB
  unfold netReward
  linarith only [U,UB]
#print axioms actual_robust_cost_vector_bound
end
end DecisionStoppingTiming.Horizon
