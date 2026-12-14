import MathProofs.SequentialFiniteRiskThirdJet

/-! Differentiate the actual normalized finite count risk at fixed forecast.
Every derivative retains the original date and fair-count probabilities. -/
open scoped BigOperators
open Finset Filter
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1200000

def averageFairRisk (F : ℕ → ℝ → ℝ → ℝ) (T : ℕ) (d : ℕ → ℕ → ℝ) : ℝ :=
  (∑ t ∈ Finset.Icc 1 T, ∑ k ∈ Finset.range (t+1), fairCount t k * F t (normalizedCount t k) (d t k))/(T:ℝ)

theorem finiteRisk_local_eq_averageFairRisk {T : ℕ} {a : ℝ}
    (ha : |localAccuracy T a| < 1) (d : ℕ → ℕ → ℝ) :
    finiteRisk T (localAccuracy T a) d = averageFairRisk (fun t z p ↦ localRiskIntegrand T t a z p) T d := by
  unfold finiteRisk averageFairRisk
  congr 1
  apply sum_congr rfl
  intro t ht
  have ht' : 0 < t := Finset.mem_Icc.mp ht |>.1
  apply sum_congr rfl
  intro k hk
  have hk' := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [local_countProbability_marginal ht' hk' ha,local_countOracle_tanh ht' hk' ha]
  simp only [localRiskIntegrand,mul_assoc]

theorem averageFairRisk_deriv {T : ℕ} {a : ℝ} {F G : ℕ → ℝ → ℝ → ℝ → ℝ} (d : ℕ → ℕ → ℝ)
    (h : ∀ t ∈ Icc 1 T, ∀ k ∈ range (t+1), HasDerivAt
      (fun x ↦ F t x (normalizedCount t k) (d t k)) (G t a (normalizedCount t k) (d t k)) a) :
    HasDerivAt (fun x ↦ averageFairRisk (fun t z p ↦ F t x z p) T d)
      (averageFairRisk (fun t z p ↦ G t a z p) T d) a := by
  have ht (t : ℕ) (hm : t ∈ Icc 1 T) := HasDerivAt.fun_sum
    (fun k hk ↦ (h t hm k hk).const_mul (fairCount t k))
  exact (HasDerivAt.fun_sum ht).div_const (T:ℝ)

theorem finiteRisk_local_jet₁ {T : ℕ} {a : ℝ} (hT : 0 < T)
    (ha : |localAccuracy T a| < 1) (d : ℕ → ℕ → ℝ) :
    HasDerivAt (fun x ↦ finiteRisk T (localAccuracy T x) d)
      (averageFairRisk (fun t z p ↦ localRiskIntegrand₁ T t a z p) T d) a := by
  have H := averageFairRisk_deriv (T := T) (a := a) (F := localRiskIntegrand T)
    (G := localRiskIntegrand₁ T) d (fun t _ k _ ↦ localRiskIntegrand_jet₁ (t := t) hT ha (normalizedCount t k) (d t k))
  apply H.congr_of_eventuallyEq
  have hc := (localAccuracy_deriv T a).continuousAt.abs
  filter_upwards [hc.eventually (p := fun y ↦ y < 1) (gt_mem_nhds ha)] with x hx
  exact finiteRisk_local_eq_averageFairRisk hx d

theorem finiteRisk_local_jet₂ {T : ℕ} {a : ℝ} (hT : 0 < T)
    (ha : |localAccuracy T a| < 1) (d : ℕ → ℕ → ℝ) :
    HasDerivAt (fun x ↦ averageFairRisk (fun t z p ↦ localRiskIntegrand₁ T t x z p) T d)
      (averageFairRisk (fun t z p ↦ localRiskIntegrand₂ T t a z p) T d) a :=
  averageFairRisk_deriv (T := T) (a := a) d (fun _ _ _ _ ↦ localRiskIntegrand_jet₂ hT ha _ _)

theorem finiteRisk_local_jet₃ {T : ℕ} {a : ℝ} (hT : 0 < T)
    (ha : |localAccuracy T a| < 1) (d : ℕ → ℕ → ℝ) :
    HasDerivAt (fun x ↦ averageFairRisk (fun t z p ↦ localRiskIntegrand₂ T t x z p) T d)
      (averageFairRisk (fun t z p ↦ localRiskIntegrand₃ T t a z p) T d) a :=
  averageFairRisk_deriv (T := T) (a := a) d (fun _ _ _ _ ↦ localRiskIntegrand_jet₃ hT ha _ _)

#print axioms finiteRisk_local_jet₁
#print axioms finiteRisk_local_jet₂
#print axioms finiteRisk_local_jet₃
end
end MathProofs.SequentialRobustLearning
