import MathProofs.DecisionStoppingAdvicePlateau
namespace DecisionStoppingAdvice
open Finset
noncomputable section

def maxCum (r g z : ℝ) (i : ℕ) := r^i*z+g*geoPrefix r i

def maxWeight (r g z : ℝ) : ℕ → ℝ
  | 0 => z
  | i+1 => g+(r-1)*maxCum r g z i

theorem geoPrefix_mul (r : ℝ) (i : ℕ) :
    geoPrefix r (i+1)=r*geoPrefix r i+1 := by
  induction i with
  | zero => simp [geoPrefix]
  | succ i IH =>
    have E : r^i=(r-1)*geoPrefix r i+1 := by linarith [geoPrefix_succ r i]
    rw [geoPrefix_succ r (i+1),IH,pow_succ,E];ring

theorem maxCum_succ (r g z : ℝ) (i : ℕ) :
    maxCum r g z (i+1)=r*maxCum r g z i+g := by
  unfold maxCum;rw [geoPrefix_mul,pow_succ];ring

theorem maxCum_nonneg (r g z : ℝ) (R : 0 ≤ r) (G : 0 ≤ g) (Z : 0 ≤ z) (i : ℕ) :
    0 ≤ maxCum r g z i := by
  unfold maxCum
  exact add_nonneg (mul_nonneg (pow_nonneg R i) Z) (mul_nonneg G (geoPrefix_nonneg r R i))

theorem maxWeight_nonneg (r g z : ℝ) (R : 1 ≤ r) (G : 0 ≤ g) (Z : 0 ≤ z) (i : ℕ) :
    0 ≤ maxWeight r g z i := by
  cases i with
  | zero => exact Z
  | succ i =>
    unfold maxWeight
    exact add_nonneg G (mul_nonneg (sub_nonneg.mpr R) (maxCum_nonneg r g z (by linarith) G Z i))

theorem maxWeight_sum (r g z : ℝ) (i : ℕ) :
    ∑ j∈range (i+1),maxWeight r g z j = maxCum r g z i := by
  induction i with
  | zero => simp [maxWeight,maxCum,geoPrefix]
  | succ i IH =>
    rw [sum_range_succ,IH,maxWeight,maxCum_succ]
    ring

theorem maxWeight_equalizer (r g z : ℝ) (i : ℕ) :
    maxWeight r g z (i+1)-(r-1)*(∑ j∈range (i+1),maxWeight r g z j)=g := by
  rw [maxWeight_sum,maxWeight];ring

theorem plateau_max_distribution (r : ℝ) (R : 1 ≤ r) (M t d : ℕ) (M0 : 0 < M) (Mt : M ≤ t)
    (Z : 0 ≤ plateauFirst r M t d) :
    (∀ i,0 ≤ maxWeight r (plateauGain r M t d) (plateauFirst r M t d) i) ∧
    (∑ j∈range (d+1),maxWeight r (plateauGain r M t d) (plateauFirst r M t d) j)=1 := by
  obtain ⟨G,_,_,_,H⟩ := plateau_gain_properties r R M t d M0 Mt
  exact ⟨maxWeight_nonneg r _ _ R G.le Z,by rw [maxWeight_sum,maxCum];linarith only [H]⟩

/-- Conditional on a maximum outside the plateau, include its last
date with probability p, and other dates uniformly. The probability
formula has a solution for every nontrivial plateau. -/
theorem plateau_inclusion_algebra (g z M t : ℝ)
    (G : 0 ≤ g) (GU : g ≤ 1) (Z : 0 ≤ z) (ZG : z ≤ g)
    (Z1 : z < 1) (T : 1 < t) (E : t*g=M-1+z) :
    let p := (g-z)/(1-z)
    0 ≤ p ∧ p ≤ 1 ∧ z+(1-z)*p=g ∧
    z*(M-1)/(t-1)+(1-z)*((M-1-p)/(t-1))=g := by
  dsimp
  have B : 0 < 1-z := by linarith
  have C : 0 < t-1 := by linarith
  refine ⟨div_nonneg (sub_nonneg.mpr ZG) B.le,?_,?_,?_⟩
  · apply (div_le_iff₀ B).2;linarith
  · field_simp
  · have X : (1-z)*((g-z)/(1-z))=g-z := by field_simp
    calc
      _ = (z*(M-1)+(1-z)*(M-1)-(1-z)*((g-z)/(1-z)))/(t-1) := by ring
      _ = g := by rw [X];apply (div_eq_iff C.ne').2;linarith

#print axioms maxWeight_sum
#print axioms plateau_max_distribution
#print axioms maxWeight_equalizer
#print axioms plateau_inclusion_algebra
end
end DecisionStoppingAdvice
