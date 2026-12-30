import Mathlib
namespace DecisionStoppingTiming.Horizon
open Finset
noncomputable section

def partialMass (h : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range (k+1), h i
def premiumMass (h : ℕ → ℝ) (b : ℝ) (k : ℕ) := max 0 (partialMass h k-b)
def increment (h : ℕ → ℝ) (b : ℝ) (k : ℕ) := premiumMass h b (k+1)-premiumMass h b k

theorem increment_bounds (h : ℕ → ℝ) (b : ℝ) (k : ℕ) (H : 0 ≤ h (k+1)) :
    0 ≤ increment h b k ∧ increment h b k ≤ h (k+1) := by
  unfold increment premiumMass partialMass
  rw [sum_range_succ]
  constructor
  · exact sub_nonneg.mpr (max_le_max_left _ (by linarith))
  · by_cases E : (∑ i ∈ range (k+1), h i) - b ≤ 0
    · rw [max_eq_left E]
      have A : max 0 ((∑ i ∈ range (k+1), h i)+h (k+1)-b) ≤ h (k+1) := max_le H (by linarith)
      linarith
    · rw [max_eq_right (le_of_not_ge E)]
      have A : max 0 ((∑ i ∈ range (k+1), h i)+h (k+1)-b) ≤
          (∑ i ∈ range (k+1), h i)-b+h (k+1) := max_le (by linarith) (by linarith)
      linarith

theorem telescope_increment (h : ℕ → ℝ) (b : ℝ) (n : ℕ) :
    (∑ k ∈ range n, increment h b k)=premiumMass h b n-premiumMass h b 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    unfold increment
    ring

theorem square_telescope (h : ℕ → ℝ) (b : ℝ) (n : ℕ) :
    2*(∑ k ∈ range n, premiumMass h b (k+1)*increment h b k)=
      premiumMass h b n^2-premiumMass h b 0^2+∑ k ∈ range n,increment h b k^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,mul_add,ih]
    unfold increment
    ring

/-- A normalized stopping comparison from the cumulative stopped certainty mass.
h is expected certainty at each stopped stage, p its probability, d cumulative cost.
The baseline b bounds each deterministic-stage normalized value, so H_t ≤ b+d_t.
There are n paid stages, with an initial free stage 0. -/
theorem sharp_horizon_upper (n : ℕ) (N:0<n) (h p d : ℕ → ℝ) (b : ℝ)
    (H : ∀ k, k≤n → 0≤h k ∧ h k≤p k)
    (D : ∀ k,k≤n → 0≤d k) (D0:d 0=0)
    (B : ∀ k,k≤n → partialMass h k≤b+d k) :
    partialMass h n-(∑ k ∈ range (n+1),d k*p k)-b ≤ (n:ℝ)/(2*(n+1)) := by
  let G:=premiumMass h b
  let e:=increment h b
  have G0:G 0=0:=by
    unfold G premiumMass
    rw [max_eq_left]
    have Q:=B 0 (Nat.zero_le _)
    linarith only [Q,D0]
  have Gnon (k:ℕ):0≤G k:=le_max_left _ _
  have GD (k:ℕ) (K:k≤n):G k≤d k:=max_le (D k K) (by linarith [B k K])
  have E (k:ℕ) (K:k<n):0≤e k ∧ e k≤p (k+1):=by
    have L:=H (k+1) (by omega)
    have Q:=increment_bounds h b k L.1
    exact ⟨Q.1,Q.2.trans L.2⟩
  have S:(∑ k ∈ range n,e k)=G n:=by
    rw [show (∑ k ∈ range n,e k)=G n-G 0 from telescope_increment h b n,G0,sub_zero]
  have Cauchy:(G n)^2≤(n:ℝ)*(∑ k ∈ range n,e k^2):=by
    have Q:=sq_sum_le_card_mul_sum_sq (s:=range n) (f:=e)
    simpa [S] using Q
  have Q:=square_telescope h b n
  change 2*(∑ k ∈ range n,G (k+1)*e k)=G n^2-G 0^2+∑ k ∈ range n,e k^2 at Q
  rw [G0] at Q
  have Cost:(∑ k ∈ range n,G (k+1)*e k)≤∑ k ∈ range (n+1),d k*p k:=by
    rw [sum_range_succ']
    simp only [D0,zero_mul,add_zero]
    exact sum_le_sum fun k K=>by
      have L: k<n:=mem_range.mp K
      exact mul_le_mul (GD (k+1) (by omega)) (E k L).2 (E k L).1 (D _ (by omega))
  have Nreal:0<(n:ℝ):=by exact_mod_cast N
  have Bound: (n+1:ℝ)*G n^2≤2*n*(∑ k ∈ range (n+1),d k*p k):=by
    have A:=mul_le_mul_of_nonneg_left Cost Nreal.le
    have B':= congrArg (fun q:ℝ=>(n:ℝ)*q) Q
    dsimp at B'
    nlinarith only [Cauchy,A,B']
  have R:partialMass h n-b≤G n:=le_max_right _ _
  have Square:0≤((n+1:ℝ)*G n-n)^2:=sq_nonneg _
  have A: G n-(∑ k ∈ range (n+1),d k*p k) ≤ (n:ℝ)/(2*(n+1)):=by
    apply (le_div_iff₀ (by positivity:0<2*((n:ℝ)+1))).mpr
    have B':=mul_le_mul_of_nonneg_left Bound (by positivity:0≤(n:ℝ)+1)
    have P: (0:ℝ) ≤ (n:ℝ)*(n-2*((n:ℝ)+1)*(G n-(∑ k ∈ range (n+1),d k*p k))):=by
      nlinarith only [B',Square]
    exact sub_nonneg.mp ((nonneg_of_mul_nonneg_right P Nreal).trans_eq (by ring))
  linarith only [R,A]

#print axioms sharp_horizon_upper
end
end DecisionStoppingTiming.Horizon
