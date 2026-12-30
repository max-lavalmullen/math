import MathProofs.DecisionStoppingTimingHorizonFamily
namespace DecisionStoppingTiming.Horizon
open Finset DecisionStoppingTiming.General
noncomputable section
universe u
variable {X:Type u} [Fintype X]

def policyReward (j₀ j₁:∀ k,History X k→ℝ) (w act:∀ k,History X k→ℝ) (k:ℕ):ℝ :=
  ∑ x,w k x*((1-act k x)*j₀ k x+act k x*j₁ k x)
def netReward (j₀ j₁:∀ k,History X k→ℝ) (w act:∀ k,History X k→ℝ) (c:ℕ→ℝ) (n:ℕ):ℝ :=
  partialMass (policyReward j₀ j₁ w act) n-∑ k ∈ range (n+1),c k*stopProbability j₀ j₁ w k

theorem normalized_reward_upper (j₀ j₁ w act:∀ k,History X k→ℝ)
    (W:∀ k x,0≤w k x) (A:∀ k x,0≤act k x ∧ act k x≤1) (k:ℕ):
    2*policyReward j₀ j₁ w act k-stopProbability j₀ j₁ w k≤hitMass j₀ j₁ w k:=by
  unfold policyReward stopProbability hitMass
  rw [mul_sum,←sum_sub_distrib]
  apply sum_le_sum
  intro x _
  have E:2*(w k x*((1-act k x)*j₀ k x+act k x*j₁ k x))-w k x*(j₀ k x+j₁ k x)=
      w k x*((1-2*act k x)*(j₀ k x-j₁ k x)):=by ring
  rw [E]
  apply mul_le_mul_of_nonneg_left _ (W k x)
  rcases le_total (j₀ k x) (j₁ k x) with H|H
  · rw [abs_of_nonpos (sub_nonpos.mpr H)]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (show 0≤2-2*act k x by linarith [(A k x).2]) (sub_nonpos.mpr H)]
  · rw [abs_of_nonneg (sub_nonneg.mpr H)]
    nlinarith only [mul_nonneg (show 0≤2*act k x by linarith [(A k x).1]) (sub_nonneg.mpr H)]

theorem normalized_total_upper (j₀ j₁ w act:∀ k,History X k→ℝ)
    (W:∀ k x,0≤w k x) (A:∀ k x,0≤act k x ∧ act k x≤1) (n:ℕ):
    2*partialMass (policyReward j₀ j₁ w act) n-partialMass (stopProbability j₀ j₁ w) n≤
      partialMass (hitMass j₀ j₁ w) n:=by
  unfold partialMass
  rw [mul_sum,←sum_sub_distrib]
  exact sum_le_sum fun k _=>normalized_reward_upper j₀ j₁ w act W A k

theorem actual_robust_payoff_bound (a₀ a₁:ℕ→X→ℝ) (p₀ p₁:ℝ)
    (A₀:∀ k x,0≤a₀ k x) (A₁:∀ k x,0≤a₁ k x)
    (E₀:∀ k,mass (a₀ k)=p₀) (E₁:∀ k,mass (a₁ k)=p₁) (T:p₀+p₁=1)
    (n:ℕ) (N:0<n) (c:ℕ→ℝ) (D:∀ k,0≤c k) (D0:c 0=0)
    (DM:∀ k,c k≤c (k+1)) (b:ℝ)
    (B:∀ k,bayes (a₀ k) (a₁ k)-c k≤b):
    ∃ j₀ j₁:∀ k,History X k→ℝ,
      j₀ 0=a₀ 0 ∧ j₁ 0=a₁ 0 ∧
      (∀ k,Joint (j₀ k) (a₀ (k+1)) (fun x y=>j₀ (k+1) (x,y))) ∧
      (∀ k,Joint (j₁ k) (a₁ (k+1)) (fun x y=>j₁ (k+1) (x,y))) ∧
      ∀ (w act:∀ k,History X k→ℝ), (∀ k x,0≤w k x) → (∀ k x,stopped w k x≤1) →
        (∀ x,stopped w n x=1) → (∀ k x,0≤act k x ∧ act k x≤1) →
        netReward j₀ j₁ w act c n-b≤(n:ℝ)/(4*(n+1)):=by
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
  have UB:=actual_horizon_upper j₀ j₁ w W WS a₀ a₁ J₀ J₁ H₀ H₁ n N (fun k=>2*c k)
    (fun k=>mul_nonneg (by norm_num) (D k)) (by simp [D0]) (2*b-1) (by
      intro k _
      rw [certainty_identity,M₀ k,M₁ k,T,V k]
      apply prefix_benchmark a₀ a₁ (fun k=>2*c k) (2*b-1) (fun k=>by dsimp;linarith only [DM k])
      intro i;linarith only [B i])
  have EC:(∑ k ∈ range (n+1),2*c k*stopProbability j₀ j₁ w k)=
      2*∑ k ∈ range (n+1),c k*stopProbability j₀ j₁ w k:=by
    simp_rw [mul_assoc,mul_sum]
  rw [EC] at UB
  unfold netReward
  have RR:(n:ℝ)/(2*(n+1))=2*((n:ℝ)/(4*(n+1))):=by field_simp <;> ring
  linarith only [U,UB,RR]
#print axioms actual_robust_payoff_bound
end
end DecisionStoppingTiming.Horizon
