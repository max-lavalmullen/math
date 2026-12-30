import MathProofs.DecisionStoppingTimingMeanProfileMeasureLaw
namespace DecisionStoppingTiming.Horizon
open MeasureTheory Finset
open scoped MeasureTheory
noncomputable section

def baselineProfile (d:ℕ→ℝ) (b:ℝ) (k:ℕ):ℝ:=b+min (d k) (1-b)

theorem baselineProfile_spec (d:ℕ→ℝ) (b:ℝ) (D0:d 0=0) (DM:Monotone d)
    (B:0≤b ∧ b≤1):
    baselineProfile d b 0=b ∧ Monotone (baselineProfile d b) ∧
      (∀ k,0≤baselineProfile d b k ∧ baselineProfile d b k≤1) ∧
      (∀ k,baselineProfile d b k-d k≤b):=by
  refine ⟨?_,?_,?_,?_⟩
  · unfold baselineProfile;rw [D0,min_eq_left (by linarith [B.2]),add_zero]
  · intro i j H;unfold baselineProfile;exact add_le_add_left (min_le_min_right _ (DM H)) _
  · intro k;unfold baselineProfile
    have H:=DM (Nat.zero_le k);rw [D0] at H
    have L:0 ≤ min (d k) (1-b):=le_min H (by linarith [B.2])
    have U:=min_le_right (d k) (1-b)
    constructor <;> linarith [B.1]
  · intro k;unfold baselineProfile;linarith [min_le_left (d k) (1-b)]

theorem mean_baseline_equality (d:ℕ→ℝ) (b:ℝ) (D0:d 0=0) (B:b≤1) (n:ℕ):
    meanProfileBound (baselineProfile d b) d n-b=fixedBaselineBound d b n:=by
  unfold meanProfileBound fixedBaselineBound
  rw [sum_range_succ']
  simp only [D0,sub_zero,max_eq_right (zero_le_one:0≤(1:ℝ)),one_mul,revealTimeMass]
  have A:baselineProfile d b 0=b:=by unfold baselineProfile;rw [D0,min_eq_left (by linarith),add_zero]
  rw [A]
  have E:(∑ k ∈ range n,max 0 (1-d (k+1))*(baselineProfile d b (k+1)-baselineProfile d b k))=
      ∑ k ∈ range n,max 0 (1-d (k+1))*(min (d (k+1)) (1-b)-min (d k) (1-b)):=by
    apply sum_congr rfl;intro k _;unfold baselineProfile;ring
  linarith only [E]

#print axioms baselineProfile_spec
#print axioms mean_baseline_equality
end
end DecisionStoppingTiming.Horizon
