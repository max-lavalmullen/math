import MathProofs.OrderValueStrongAverage.RepeatMaximum
import MathProofs.OrderValueHeterogeneousSure.TwoActive
import MathProofs.OrderValueActiveCounts.ExactActive3
import MathProofs.OrderValueActiveCounts.ExactActive4
import MathProofs.OrderValueSureSymmetry.Group42Actual
import MathProofs.OrderValueActiveCounts.AverageExact5
import MathProofs.OrderValueActiveCounts.AverageExact6
import MathProofs.OrderValueActiveCounts.AverageExact7
import MathProofs.OrderValueActiveCounts.AverageExact8
import MathProofs.OrderValueActiveCounts.AverageExact9
import MathProofs.OrderValueActiveCounts.AverageExact10
import MathProofs.OrderValueActiveCounts.AverageExact11
import MathProofs.OrderValueActiveCounts.AverageExact12
import MathProofs.OrderValueActiveCounts.AverageExact13
import MathProofs.OrderValueActiveCounts.AverageExact14
import MathProofs.OrderValueActiveCounts.AverageExact15
import MathProofs.OrderValueActiveCounts.AverageExact16
import MathProofs.OrderValueActiveCounts.AverageExact17
import MathProofs.OrderValueActiveCounts.AverageExact18
import MathProofs.OrderValueActiveCounts.AverageExact19
import MathProofs.OrderValueStrongAverage.Actual20
import MathProofs.OrderValueStrongAverage.Actual21
import MathProofs.OrderValueStrongAverage.Actual22
import MathProofs.OrderValueStrongAverage.Actual23
import MathProofs.OrderValueStrongAverage.Actual24
import MathProofs.OrderValueStrongAverage.Actual25
import MathProofs.OrderValueStrongAverage.Actual26
import MathProofs.OrderValueStrongAverage.Actual27
import MathProofs.OrderValueStrongAverage.Actual28
import MathProofs.OrderValueStrongAverage.Actual29
import MathProofs.OrderValueStrongAverage.Actual30
import MathProofs.OrderValueStrongAverage.Actual31
import MathProofs.OrderValueStrongAverage.Actual32
import MathProofs.OrderValueStrongAverage.Actual33
import MathProofs.OrderValueStrongAverage.Actual34
import MathProofs.OrderValueStrongAverage.Actual35
import MathProofs.OrderValueStrongAverage.Actual36
import MathProofs.OrderValueStrongAverage.Actual37
import MathProofs.OrderValueStrongAverage.Actual38
import MathProofs.OrderValueStrongAverage.Actual39
import MathProofs.OrderValueStrongAverage.Actual40
import MathProofs.OrderValueStrongAverage.Actual41

namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cutoff (m:ℕ):ℕ:=[0, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7].getD m 0

theorem cutoff_le (m:ℕ)(hm:1≤m)(hm':m≤41):cutoff m≤m:=by
  interval_cases m <;> decide +kernel

/-- Exact optimum over the repeated-lower family at every smaller positive active
cardinality. -/
theorem smaller_cutoff_max (m k:ℕ)(hm:1≤m)(hm':m≤41)(hk:k≤m):
    loss m k≤loss m (cutoff m):=by
  apply cutoff_max_from_neighbors m (cutoff m) k (cutoff_le m hm hm') hk
  · interval_cases m <;> norm_num [cutoff,slope]
  · interval_cases m <;> norm_num [cutoff,slope]

/-- Every arbitrary integrable one-random-offer panel with 1 to 41 active
lower sure labels is bounded by the corresponding repeated-lower optimum. -/
theorem no_smaller_symmetry_break {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)
    {n:ℕ}(hn:2≤n)(c:Fin n→NNReal)(x b:Fin n)(bx:b≠x)
    (bounds:∀ i,i≠x → (c i:ℝ)≤(c b:ℝ))
    (m:ℕ)(hm:1≤m)(hm':m≤41)
    (active:(activeSet (integralStage P X) (c b:ℝ) c (((univ:Finset (Fin n)).erase x).erase b)).card=m):
    (1-loss m (cutoff m))*revealedOrder (oneRandomStages (integralStage P X) c x)≤
      hiddenOrder (oneRandomStages (integralStage P X) c x):=by
  interval_cases m
  · have K:loss 1 (cutoff 1)=(1/25:ℝ):=by
      have E:cutoff 1=1:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=heterogeneous_one_random_integrable P X hx ix px hn c x
    linarith only [H]
  · have K:loss 2 (cutoff 2)=(2/51:ℝ):=by
      have E:cutoff 2=1:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_two_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 3 (cutoff 3)=(5/136:ℝ):=by
      have E:cutoff 3=2:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_3_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 4 (cutoff 4)=(7/205:ℝ):=by
      have E:cutoff 4=2:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_4_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 5 (cutoff 5)=(1/32:ℝ):=by
      have E:cutoff 5=2:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_5_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 6 (cutoff 6)=(1/35:ℝ):=by
      have E:cutoff 6=2:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_6_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 7 (cutoff 7)=(9/338:ℝ):=by
      have E:cutoff 7=3:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_7_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 8 (cutoff 8)=(7/282:ℝ):=by
      have E:cutoff 8=3:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_8_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 9 (cutoff 9)=(8/345:ℝ):=by
      have E:cutoff 9=3:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_9_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 10 (cutoff 10)=(27/1243:ℝ):=by
      have E:cutoff 10=3:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_10_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 11 (cutoff 11)=(19/930:ℝ):=by
      have E:cutoff 11=4:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_11_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 12 (cutoff 12)=(42/2171:ℝ):=by
      have E:cutoff 12=4:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_12_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 13 (cutoff 13)=(23/1253:ℝ):=by
      have E:cutoff 13=4:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_13_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 14 (cutoff 14)=(10/573:ℝ):=by
      have E:cutoff 14=4:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_14_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 15 (cutoff 15)=(27/1624:ℝ):=by
      have E:cutoff 15=4:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_15_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 16 (cutoff 16)=(58/3655:ℝ):=by
      have E:cutoff 16=4:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_16_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 17 (cutoff 17)=(25/1647:ℝ):=by
      have E:cutoff 17=5:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_17_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 18 (cutoff 18)=(80/5491:ℝ):=by
      have E:cutoff 18=5:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_18_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 19 (cutoff 19)=(17/1214:ℝ):=by
      have E:cutoff 19=5:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_19_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 20 (cutoff 20)=(5/371:ℝ):=by
      have E:cutoff 20=5:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_20_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 21 (cutoff 21)=(1/77:ℝ):=by
      have E:cutoff 21=5:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_21_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 22 (cutoff 22)=(100/7981:ℝ):=by
      have E:cutoff 22=5:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_22_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 23 (cutoff 23)=(35/2892:ℝ):=by
      have E:cutoff 23=5:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_23_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 24 (cutoff 24)=(11/940:ℝ):=by
      have E:cutoff 24=5:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_24_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 25 (cutoff 25)=(135/11908:ℝ):=by
      have E:cutoff 25=6:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_25_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 26 (cutoff 26)=(47/4275:ℝ):=by
      have E:cutoff 26=6:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_26_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 27 (cutoff 27)=(7/656:ℝ):=by
      have E:cutoff 27=6:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_27_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 28 (cutoff 28)=(153/14761:ℝ):=by
      have E:cutoff 28=6:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_28_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 29 (cutoff 29)=(53/5260:ℝ):=by
      have E:cutoff 29=6:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_29_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 30 (cutoff 30)=(55/5611:ℝ):=by
      have E:cutoff 30=6:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_30_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 31 (cutoff 31)=(171/17920:ℝ):=by
      have E:cutoff 31=6:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_31_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 32 (cutoff 32)=(59/6347:ℝ):=by
      have E:cutoff 32=6:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_32_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 33 (cutoff 33)=(210/23171:ℝ):=by
      have E:cutoff 33=7:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_33_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 34 (cutoff 34)=(31/3505:ℝ):=by
      have E:cutoff 34=7:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_34_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 35 (cutoff 35)=(112/12969:ℝ):=by
      have E:cutoff 35=7:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_35_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 36 (cutoff 36)=(231/27380:ℝ):=by
      have E:cutoff 36=7:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_36_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 37 (cutoff 37)=(34/4123:ℝ):=by
      have E:cutoff 37=7:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_37_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 38 (cutoff 38)=(245/30381:ℝ):=by
      have E:cutoff 38=7:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_38_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 39 (cutoff 39)=(63/7985:ℝ):=by
      have E:cutoff 39=7:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_39_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 40 (cutoff 40)=(259/33538:ℝ):=by
      have E:cutoff 40=7:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_40_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · have K:loss 41 (cutoff 41)=(38/5025:ℝ):=by
      have E:cutoff 41=7:=by decide +kernel
      rw [E,loss_closed _ _ (by decide)]
      norm_num
    rw [K]
    have H:=actual_integrable_41_active P X hx ix px c x b bx bounds active
    linarith only [H]

theorem repeated_smaller_sharpness (m:ℕ)(hm:1≤m)(hm':m≤41)(ε:ℝ)(he:0<ε):
    ∃ (X:Law 2)(B:NNReal),
      let x:Fin (m+2):=⟨0,by omega⟩
      let b:Fin (m+2):=⟨1,by omega⟩
      let c:=repeatedSure b B
      let G:=oneRandomStages (stop X) c x
      0<revealedOrder G ∧
      (activeSet (stop X) B c (((univ:Finset (Fin (m+2))).erase x).erase b)).card=m ∧
      hiddenOrder G/revealedOrder G<1-loss m (cutoff m)+ε:=
  actual_repeated_near m (cutoff m) ε he

#print axioms smaller_cutoff_max
#print axioms no_smaller_symmetry_break
#print axioms repeated_smaller_sharpness
#print axioms Group42.heterogeneous_42_beats_repeated
#print axioms Group42.max_repeated_42
#print axioms Group42.every_repeated_42_bound
end
end StrongAverage
end HeterogeneousSure
end OrderValue
