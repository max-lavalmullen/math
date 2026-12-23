import MathProofs.PersuasionWeakDirectOracle

/-! The d=0 case is genuinely trivial: with a single possible state
every positive-mass signal has the same posterior and the unique
prior-best receiver action is the only one that can occur. -/
namespace JointPriorBiasPersuasion
open Set
noncomputable section
variable {A : Type*} [Fintype A]

theorem one_state_default_is_only_positive_column
    (μ : Fin 1 → ℝ) (α : ℝ) (u : A → Fin 1 → ℝ) (a₀ : A)
    (hp : strictlyWins μ α u a₀ (fun _ ↦ 1)) {x : A → Fin 1 → ℝ}
    (hx : x∈weakDirectSet μ α u) :
    ∀ a, a≠a₀ → x a 0=0 := by
  intro a ha
  by_contra h
  have he : x a=(x a 0) • (fun _ : Fin 1 ↦ (1:ℝ)) := by
    funext i
    fin_cases i
    simp
  have hh := (strictlyWins_smul μ (fun _ ↦ 1) α (x a 0) u a₀
      (lt_of_le_of_ne (hx.1.1 a 0) (Ne.symm h))).2 hp
  rw [← he] at hh
  exact (not_lt_of_ge (hx.2 a a₀)) (hh a ha)

theorem one_state_oracle_payoff_constant
    (μ : Fin 1 → ℝ) (hμ : ∑ i,μ i=1) (α : ℝ) (u s : A → Fin 1 → ℝ) (a₀ : A)
    (hp : strictlyWins μ α u a₀ (fun _ ↦ 1)) {x : A → Fin 1 → ℝ}
    (hx : x∈weakDirectSet μ α u) :
    directSenderObjective μ s x=s a₀ 0 := by
  classical
  have hz := one_state_default_is_only_positive_column μ α u a₀ hp hx
  have h1 : x a₀ 0=1 := by
    have H := hx.1.2 0
    rwa [Finset.sum_eq_single a₀ (fun a _ ha ↦ hz a ha) (by simp)] at H
  have hμ0 : μ 0=1 := by simpa using hμ
  unfold directSenderObjective
  rw [Fin.sum_univ_one,hμ0,one_mul,Finset.sum_eq_single a₀ (fun a _ ha ↦ by simp [hz a ha]) (by simp),
    h1,one_mul]

#print axioms one_state_default_is_only_positive_column
#print axioms one_state_oracle_payoff_constant

end
end JointPriorBiasPersuasion
