import MathProofs.DecisionStoppingTimingHorizon
namespace DecisionStoppingTiming.Horizon
open Finset
noncomputable section

theorem weighted_prefix_identity (p : ℕ→ℝ) (n:ℕ):
    (∑ k ∈ range (n+1),(k:ℝ)*p k)+ ∑ k ∈ range n,partialMass p k =
    (n:ℝ)*partialMass p n := by
  induction n with
  | zero => simp [partialMass]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ (f:=partialMass p)]
    have HE:partialMass p (n+1)=partialMass p n+p (n+1):=by
      unfold partialMass;rw [sum_range_succ]
    rw [HE,Nat.cast_succ]
    ring_nf at *
    linarith only [ih]

theorem prefix_grid_sum (n:ℕ):(∑ k ∈ range n,((k:ℝ)+1))=(n:ℝ)*(n+1)/2:=by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.cast_succ];ring

/-- Perfect revelation at the last stage and progressively larger free
revelation probabilities imply this upper bound on the expected delay cost
for the policy that stops on the first revealing signal. -/
theorem grid_cost_upper (n:ℕ) (p:ℕ→ℝ)
    (T:partialMass p n=1)
    (F:∀ k,k<n→((k:ℝ)+1)/(n+1)≤partialMass p k):
    (∑ k ∈ range (n+1),(k:ℝ)/(n+1)*p k)≤(n:ℝ)/(2*(n+1)):=by
  have N:0<(n:ℝ)+1:=by positivity
  have A:(n:ℝ)/2≤∑ k ∈ range n,partialMass p k:=by
    calc
      _ = ∑ k ∈ range n,((k:ℝ)+1)/(n+1) := by
        rw [←sum_div,prefix_grid_sum];field_simp;ring
      _ ≤ _:=sum_le_sum fun k K=>F k (mem_range.mp K)
  have E:=weighted_prefix_identity p n
  rw [T,mul_one] at E
  have E':(∑ k ∈ range (n+1),(k:ℝ)*p k)≤(n:ℝ)/2:=by linarith
  have Q:(∑ k ∈ range (n+1),(k:ℝ)/(n+1)*p k)=(∑ k ∈ range (n+1),(k:ℝ)*p k)/(n+1):=by
    rw [sum_div];apply sum_congr rfl;intro k _;ring
  rw [Q]
  calc
    _ ≤ ((n:ℝ)/2)/(n+1) := div_le_div_of_nonneg_right E' N.le
    _ = _ := by field_simp <;> ring

/-- For a finite trajectory distribution with a first reveal time, the CDF
of stopping dominates every one-stage reveal probability. -/
theorem first_reveal_cdf {Ω:Type*} [Fintype Ω] (μ:Ω→ℝ) (P:∀ x,0≤μ x)
    (τ:Ω→ℕ) (reveal:ℕ→Ω→Prop) [∀ k x,Decidable (reveal k x)]
    (R:∀ k x,reveal k x→τ x≤k) (k:ℕ):
    (∑ x,if reveal k x then μ x else 0)≤
      partialMass (fun i=>∑ x,if τ x=i then μ x else 0) k:=by
  unfold partialMass
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  rw [sum_ite_eq (range (k+1)) (τ x)]
  split_ifs with A B
  · exact le_rfl
  · have Q:=R k x A
    have E:τ x∈range (k+1):=mem_range.mpr (by omega)
    contradiction
  · exact P x
  · exact le_rfl

theorem first_reveal_total {Ω:Type*} [Fintype Ω] (μ:Ω→ℝ)
    (τ:Ω→ℕ) (n:ℕ) (T:∀ x,τ x≤n) (M:∑ x,μ x=1):
    partialMass (fun i=>∑ x,if τ x=i then μ x else 0) n=1:=by
  unfold partialMass
  rw [sum_comm,←M]
  apply sum_congr rfl
  intro x _
  rw [sum_ite_eq (range (n+1)) (τ x)]
  simp [mem_range,Nat.lt_succ_of_le (T x)]

theorem arbitrary_coupling_reveal_cost {Ω:Type*} [Fintype Ω] (μ:Ω→ℝ)
    (P:∀ x,0≤μ x) (M:∑ x,μ x=1)
    (τ:Ω→ℕ) (reveal:ℕ→Ω→Prop) [∀ k x,Decidable (reveal k x)]
    (n:ℕ) (T:∀ x,τ x≤n) (R:∀ k x,reveal k x→τ x≤k)
    (F:∀ k,k<n→(∑ x,if reveal k x then μ x else 0)=((k:ℝ)+1)/(n+1)):
    (∑ k ∈ range (n+1),(k:ℝ)/(n+1)*(∑ x,if τ x=k then μ x else 0))≤(n:ℝ)/(2*(n+1)):=by
  apply grid_cost_upper n _ (first_reveal_total μ τ n T M)
  intro k K
  rw [←F k K]
  exact first_reveal_cdf μ P τ reveal R k

#print axioms grid_cost_upper
#print axioms arbitrary_coupling_reveal_cost
end
end DecisionStoppingTiming.Horizon
