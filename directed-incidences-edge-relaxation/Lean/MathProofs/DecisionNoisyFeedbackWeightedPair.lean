import MathProofs.DecisionNoisyFeedbackWeighted
namespace DecisionNoisyFeedback
open Finset
noncomputable section
variable {X B Y M : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype Y] [DecidableEq Y]
  [Fintype M] [DecidableEq M] [Nonempty M]

/-- Weighted binary Bayes decision, with zero mass outside the context. -/
theorem weighted_pair_peak (Q:B→Y→ℝ) (QN:∀ b y,0≤Q b y)
    (e:Y→X→M) (q:ContextPoint X→ℝ) (x z:X) (b:B) (a:M)
    (N:∀ v,0≤q ({x,z},v)) (Z:∀ v,v≠x→v≠z→q ({x,z},v)=0) :
    weightedPeak Q e q {x,z} b a =
      max (q ({x,z},x)*mass Q e b x a) (q ({x,z},z)*mass Q e b z a) := by
  apply le_antisymm
  · unfold weightedPeak
    apply max'_le
    intro u hu
    obtain ⟨v,_,rfl⟩:=mem_image.mp hu
    by_cases hx:v=x
    · subst v;exact le_max_left _ _
    by_cases hz:v=z
    · subst v;exact le_max_right _ _
    rw [Z v hx hz,zero_mul]
    exact (mul_nonneg (N x) (mass_nonneg Q QN e b x a)).trans (le_max_left _ _)
  · exact max_le (weighted_peak_bound Q e q {x,z} b a x) (weighted_peak_bound Q e q {x,z} b a z)

theorem weighted_pair_branch_formula (Q:B→Y→ℝ) (QN:∀ b y,0≤Q b y) (QS:∀ b,∑ y,Q b y=1)
    (e:Y→X→M) (q:ContextPoint X→ℝ) (x z:X) (b:B)
    (N:∀ v,0≤q ({x,z},v)) (Z:∀ v,v≠x→v≠z→q ({x,z},v)=0) :
    weightedBranch Q e q {x,z} b =
      (q ({x,z},x)+q ({x,z},z)+∑ a,|q ({x,z},x)*mass Q e b x a-q ({x,z},z)*mass Q e b z a|)/2 := by
  unfold weightedBranch
  simp_rw [weighted_pair_peak Q QN e q x z b _ N Z,max_def]
  have F (a:M): (if q ({x,z},x)*mass Q e b x a≤q ({x,z},z)*mass Q e b z a then
     q ({x,z},z)*mass Q e b z a else q ({x,z},x)*mass Q e b x a)=
     (q ({x,z},x)*mass Q e b x a+q ({x,z},z)*mass Q e b z a+
       |q ({x,z},x)*mass Q e b x a-q ({x,z},z)*mass Q e b z a|)/2:=by
    split_ifs with h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)];ring
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))];ring
  simp_rw [F,←sum_div,sum_add_distrib,←mul_sum,mass_sum Q QS e b, mul_one]

#print axioms weighted_pair_peak
#print axioms weighted_pair_branch_formula
end
end DecisionNoisyFeedback
