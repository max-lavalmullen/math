import MathProofs.OrderValueStrongAverage.RepeatMaximum
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0

theorem multi_cutoff_max_low (m k:ℕ)(hm:50≤m)(hm':m≤53)(hk:k≤m):
    loss m k≤loss m 8:=by
  apply cutoff_max_from_neighbors m 8 k (by omega) hk
  · interval_cases m <;> norm_num [slope]
  · interval_cases m <;> norm_num [slope]

theorem multi_cutoff_max_high (m k:ℕ)(hm:54≤m)(hm':m≤55)(hk:k≤m):
    loss m k≤loss m 9:=by
  apply cutoff_max_from_neighbors m 9 k (by omega) hk
  · interval_cases m <;> norm_num [slope]
  · interval_cases m <;> norm_num [slope]

theorem multi_repeat_strict_50:
    loss 50 8 < 1-(74843805256154231/75324575759831440:ℝ):=by
  rw [loss_closed _ _ (by decide)]
  norm_num
#print axioms multi_repeat_strict_50

theorem multi_repeat_strict_51:
    loss 51 8 < 1-(58919608455846154/59291637501457725:ℝ):=by
  rw [loss_closed _ _ (by decide)]
  norm_num
#print axioms multi_repeat_strict_51

theorem multi_repeat_strict_52:
    loss 52 8 < 1-(283769773110327983529/285531555341179674800:ℝ):=by
  rw [loss_closed _ _ (by decide)]
  norm_num
#print axioms multi_repeat_strict_52

theorem multi_repeat_strict_53:
    loss 53 8 < 1-(3958815024031245427312/3982988601691701112875:ℝ):=by
  rw [loss_closed _ _ (by decide)]
  norm_num
#print axioms multi_repeat_strict_53

theorem multi_repeat_strict_54:
    loss 54 9 < 1-(178162107458786764952363/179232393335225439108900:ℝ):=by
  rw [loss_closed _ _ (by decide)]
  norm_num
#print axioms multi_repeat_strict_54

theorem multi_repeat_strict_55:
    loss 55 9 < 1-(5724643057345345367410569/5758487109347072405905600:ℝ):=by
  rw [loss_closed _ _ (by decide)]
  norm_num
#print axioms multi_repeat_strict_55

#print axioms multi_cutoff_max_low
#print axioms multi_cutoff_max_high
end
end StrongAverage
end HeterogeneousSure
end OrderValue
