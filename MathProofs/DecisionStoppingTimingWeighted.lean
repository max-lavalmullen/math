import MathProofs.DecisionStoppingTimingGeneralBound
namespace DecisionStoppingTiming.General
open Finset
noncomputable section
variable {X Y:Type*} [Fintype X] [Fintype Y]

def scale {A:Type*} (d:ℝ) (a:A→ℝ):A→ℝ:=fun x=>d*a x
def scaleJoint (d:ℝ) (j:X→Y→ℝ):X→Y→ℝ:=fun x y=>d*j x y

theorem scale_mass {A:Type*} [Fintype A] (d:ℝ) (a:A→ℝ):
    mass (scale d a)=d*mass a:=by
  unfold mass scale
  rw [mul_sum]

/-- A coupling of nonnegative state-weighted payoff masses lifts to an
actual coupling of the original probability masses, including zero
payoff stakes. This isolates the part of general binary-action utility
normalization where a naive division by the stakes would fail. -/
theorem lift_weighted_joint (a:X→ℝ) (b:Y→ℝ) (A:∀ x,0 ≤ a x) (B:∀ y,0 ≤ b y)
    (E:mass a=mass b) (d:ℝ) (D:0 ≤ d) (k:X→Y→ℝ)
    (K:Joint (scale d a) (scale d b) k):
    ∃ j:X→Y→ℝ,Joint a b j ∧ scaleJoint d j=k := by
  by_cases H:d=0
  · refine ⟨productCouple a b,⟨product_nonneg a b A B,product_rows a b A E,product_cols a b B E⟩,?_⟩
    funext x y
    have R:=K.2.1 x
    rw [H] at R
    simp [scale] at R
    have U:k x y ≤ ∑ z,k x z:=single_le_sum (fun z _=>K.1 x z) (mem_univ y)
    have Q:k x y=0:=by linarith [K.1 x y]
    simp [scaleJoint,H,Q]
  · have P:0 < d:=lt_of_le_of_ne D (Ne.symm H)
    let j:=fun x y=>k x y/d
    refine ⟨j,⟨fun x y=>div_nonneg (K.1 x y) D,?_,?_⟩,?_⟩
    · intro x
      unfold j
      rw [←sum_div,K.2.1]
      unfold scale
      field_simp
    · intro y
      unfold j
      rw [←sum_div,K.2.2]
      unfold scale
      field_simp
    · funext x y
      unfold scaleJoint j
      field_simp

/-- Weighted binary classification least-favorable common-law coupling.
This includes arbitrary opposite statewise preferences after subtracting
a state-specific utility constant. -/
theorem weighted_least_favorable_joint (a₀ a₁:X→ℝ) (b₀ b₁:Y→ℝ)
    (A₀:∀ x,0 ≤ a₀ x) (A₁:∀ x,0 ≤ a₁ x)
    (B₀:∀ y,0 ≤ b₀ y) (B₁:∀ y,0 ≤ b₁ y)
    (E₀:mass a₀=mass b₀) (E₁:mass a₁=mass b₁)
    (d₀ d₁:ℝ) (D₀:0 ≤ d₀) (D₁:0 ≤ d₁):
    ∃ j₀ j₁:X→Y→ℝ,Joint a₀ b₀ j₀ ∧ Joint a₁ b₁ j₁ ∧
      jointBayes (scaleJoint d₀ j₀) (scaleJoint d₁ j₁)=
      max (bayes (scale d₀ a₀) (scale d₁ a₁)) (bayes (scale d₀ b₀) (scale d₁ b₁)) := by
  obtain ⟨k₀,k₁,K₀,K₁,Q⟩:=least_favorable_joint (scale d₀ a₀) (scale d₁ a₁) (scale d₀ b₀) (scale d₁ b₁)
    (fun x=>mul_nonneg D₀ (A₀ x)) (fun x=>mul_nonneg D₁ (A₁ x)) (fun y=>mul_nonneg D₀ (B₀ y)) (fun y=>mul_nonneg D₁ (B₁ y))
    (by rw [scale_mass,scale_mass,E₀]) (by rw [scale_mass,scale_mass,E₁])
  obtain ⟨j₀,J₀,L₀⟩:=lift_weighted_joint a₀ b₀ A₀ B₀ E₀ d₀ D₀ k₀ K₀
  obtain ⟨j₁,J₁,L₁⟩:=lift_weighted_joint a₁ b₁ A₁ B₁ E₁ d₁ D₁ k₁ K₁
  exact ⟨j₀,j₁,J₀,J₁,by rw [L₀,L₁,Q]⟩

#print axioms weighted_least_favorable_joint
end
end DecisionStoppingTiming.General
