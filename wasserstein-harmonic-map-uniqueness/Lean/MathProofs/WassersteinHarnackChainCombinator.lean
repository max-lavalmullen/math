import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A scale-invariant Harnack chain on a thick parametrized path.
The result uses only the local comparison in radius-five balls.
There is no boundary change-of-pole assertion here. -/
open Set Metric
open scoped NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X : Type*} [PseudoMetricSpace X]

theorem harnack_iterate_discrete {C : ℝ} (C0 : 0 ≤ C) {n : ℕ}
    (f : ℕ → ℝ) (step : ∀ j < n, f j ≤ C*f (j+1)) :
    f 0 ≤ C^n*f n := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have e : (fun j ↦ f (j+1)) 0 ≤ C^n*(fun j ↦ f (j+1)) n :=
      ih _ (fun j jn ↦ step (j+1) (Nat.succ_lt_succ jn))
    calc
      _ ≤ C*f (0+1) := step 0 (Nat.succ_pos _)
      _ ≤ C*(C^n*f (n+1)) := mul_le_mul_of_nonneg_left e C0
      _ = _ := by rw [pow_succ]; ring

set_option maxHeartbeats 1000000 in
theorem harnack_lipschitz_path_bound {Ω : Set X} {f : X → ℝ} {C r : ℝ}
    (C0 : 0 ≤ C) (r0 : 0 < r)
    (step : ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y ≤ r →
      closedBall y (5*r) ⊆ Ω → f x ≤ C*f y)
    (path : ℝ → X) {L : ℝ≥0} (lip : LipschitzOnWith L path (Icc (0:ℝ) 1))
    (thick : ∀ t ∈ Icc (0:ℝ) 1, closedBall (path t) (5*r) ⊆ Ω)
    {n : ℕ} (n0 : 0 < n) (spacing : (L:ℝ) ≤ (n:ℝ)*r) :
    f (path 0) ≤ C^n*f (path 1) := by
  let t (j : ℕ) : ℝ := (j:ℝ)/n
  have nr : 0 < (n:ℝ) := by exact_mod_cast n0
  have mem (j : ℕ) (hj : j ≤ n) : t j ∈ Icc (0:ℝ) 1 := by
    have e : (j:ℝ) ≤ n := by exact_mod_cast hj
    refine ⟨div_nonneg (Nat.cast_nonneg _) nr.le,?_⟩
    exact (div_le_iff₀ nr).mpr (by simpa only [one_mul] using e)
  have ins (j : ℕ) (hj : j ≤ n) : path (t j) ∈ Ω :=
    thick (t j) (mem j hj) (mem_closedBall_self (by positivity))
  have adj (j : ℕ) : dist (t j) (t (j+1)) = 1/(n:ℝ) := by
    rw [Real.dist_eq]
    change |(j:ℝ)/n - ((j+1:ℕ):ℝ)/n| = _
    rw [Nat.cast_add,Nat.cast_one,← sub_div]
    rw [show (j:ℝ) - ((j:ℝ)+1) = -1 by ring,neg_div,abs_neg,abs_of_pos (one_div_pos.mpr nr)]
  have h (j : ℕ) (hj : j < n) : f (path (t j)) ≤ C*f (path (t (j+1))) := by
    have xy := lip.dist_le_mul (t j) (mem j hj.le) (t (j+1)) (mem (j+1) (Nat.succ_le_of_lt hj))
    rw [adj] at xy
    have tr : (L:ℝ)*(1/n) ≤ r := by
      rw [mul_one_div]
      exact (div_le_iff₀ nr).mpr (by rwa [mul_comm])
    exact step _ (ins j hj.le) _ (ins (j+1) (Nat.succ_le_of_lt hj)) (xy.trans tr)
      (thick _ (mem (j+1) (Nat.succ_le_of_lt hj)))
  have ans := harnack_iterate_discrete C0 (fun j ↦ f (path (t j))) h
  have z : t 0 = 0 := by simp [t]
  have e : t n = 1 := by simp [t,nr.ne']
  simpa only [z,e] using ans

theorem harnack_scale_invariant_path_bound {Ω : Set X} {f : X → ℝ} {C A : ℝ}
    (C0 : 0 ≤ C) :
    ∃ n : ℕ, 0 < n ∧ ∀ {r : ℝ} (r0 : 0 < r)
      (step : ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y ≤ r →
        closedBall y (5*r) ⊆ Ω → f x ≤ C*f y)
      (path : ℝ → X) {L : ℝ≥0}
      (lip : LipschitzOnWith L path (Icc (0:ℝ) 1))
      (length : (L:ℝ) ≤ A*r)
      (thick : ∀ t ∈ Icc (0:ℝ) 1, closedBall (path t) (5*r) ⊆ Ω),
      f (path 0) ≤ C^n*f (path 1) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 A)
  have nR : (0:ℝ) < n := zero_lt_one.trans ((le_max_left _ _).trans_lt hn)
  have n0 : 0 < n := by exact_mod_cast nR
  refine ⟨n,n0,?_⟩
  intro r r0 step path L lip length thick
  exact harnack_lipschitz_path_bound C0 r0 step path lip thick n0
    (length.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hn.le) r0.le))

#print axioms harnack_iterate_discrete
#print axioms harnack_lipschitz_path_bound
#print axioms harnack_scale_invariant_path_bound
end
end WassersteinHarmonicMapUniqueness
