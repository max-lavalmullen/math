import MathProofs.CorrelationGapBlockMixtureContraction
namespace MathProofs.DiametralMixtures
open Finset
noncomputable section
set_option maxHeartbeats 600000
variable {α ι:Type*} [Fintype α] [Fintype ι] [DecidableEq ι]

def oneHot (i:ι)(j:ι):ℝ:=if j=i then 1 else 0
theorem oneHot_nonneg (i j:ι):0 ≤ oneHot i j:=by unfold oneHot;split <;> norm_num
theorem oneHot_sum(i:ι):∑j,oneHot i j=1:=by
  unfold oneHot
  rw [sum_eq_single i]
  · simp
  · intro j _ h;simp [h]
  · simp
theorem oneHot_mix(P:ι→α→ℝ)(i:ι):mix P (oneHot i)=P i:=by
  apply mix_single P _ (oneHot_sum i) i
  intro j hj;simp [oneHot,hj]
theorem oneHot_tv (i j:ι)(h:i≠j):tv (oneHot i) (oneHot j)=1:=by
  unfold tv
  have H:(∑k∈({i,j}:Finset ι),|oneHot i k-oneHot j k|)=∑k,|oneHot i k-oneHot j k|:=by
    apply sum_subset (subset_univ _)
    intro k _ hk
    have N:k≠i∧k≠j:=by simpa using hk
    simp [oneHot,N]
  rw [←H,sum_pair h]
  simp [oneHot,h,h.symm]

theorem vertex_pair_attains(P:ι→α→ℝ)(i j:ι)(h:i≠j):
    ∃a b:ι→ℝ,(∀k,0 ≤ a k)∧(∀k,0 ≤ b k)∧∑k,a k=1∧∑k,b k=1∧
      tv a b=1∧tv (mix P a) (mix P b)=tv (P i) (P j):=by
  refine ⟨oneHot i,oneHot j,oneHot_nonneg _,oneHot_nonneg _,oneHot_sum _,oneHot_sum _,oneHot_tv _ _ h,?_⟩
  rw [oneHot_mix,oneHot_mix]

#print axioms oneHot_tv
#print axioms vertex_pair_attains
end
end MathProofs.DiametralMixtures
