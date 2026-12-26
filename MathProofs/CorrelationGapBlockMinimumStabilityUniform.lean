import MathProofs.CorrelationGapBlockMinimumStabilityCore
namespace MathProofs.CorrelationGapBlockGridReduction
open Finset
noncomputable section
set_option maxHeartbeats 0

theorem min_signed_uniform_bound {T:Type*}[Fintype T][DecidableEq T]
    (c:Fin 4 → T)(inj:Function.Injective c)(α:T → Fin 4 → ℝ)
    (p:T → ℝ)(w:Fin 4 → ℝ)
    (pn:∀x,0≤ p x)(A:∀i,α (c i)=basisCoord i)
    (H:∀i,w i=∑x,p x*α x i)
    (cost:T → ℝ)(Z:∀i,cost (c i)=0)(K:ℝ)
    (B:∀σ:Fin 4 → ℝ,(∀i,σ i=1∨σ i= -1) →
        ∀x,(∀i,x≠ c i) → minSignedReward c α σ x≤ K*cost x):
    tvDistance p (basisMass c w)≤ K*(∑x,p x*cost x):=by
  obtain ⟨σ,ss,he⟩:=(min_signed_reward_representation c inj α p w pn A H).2
  rw [he]
  have V:∀x,p x*minSignedReward c α σ x≤ p x*(K*cost x):=by
    intro x
    apply mul_le_mul_of_nonneg_left _ (pn x)
    by_cases C:∃i,x=c i
    · obtain ⟨i,rfl⟩:=C
      rw [minSignedReward,if_pos ⟨i,rfl⟩,Z i,mul_zero]
    · exact B σ ss x (fun i h=>C ⟨i,h⟩)
  have Q:=sum_le_sum (fun x (_:x∈(Finset.univ:Finset T))=>V x)
  have E:(∑x,p x*(K*cost x))=K*(∑x,p x*cost x):=by
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    ring
  rwa [E] at Q

#print axioms min_signed_uniform_bound
end
end MathProofs.CorrelationGapBlockGridReduction
