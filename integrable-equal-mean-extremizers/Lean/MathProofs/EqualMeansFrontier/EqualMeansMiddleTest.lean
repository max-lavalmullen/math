import MathProofs.EqualMeansFrontier.EqualMeansMiddleSlack
namespace OrderValue
noncomputable section

def shoulderRound (m x : ℝ) : ℝ := if x≤1 then 0 else m

theorem unit_shoulder_round_error {n : ℕ} (Y : Law n) (my : mu Y=1) (m : ℝ) (hm : 0≤m) :
    lawTest Y (fun x => |x-shoulderRound m x|) =
      1-m*tailProbability Y 1+2*shoulderShortfall Y m := by
  have P (x : ℝ) (x0 : 0≤x) :
      |x-shoulderRound m x|=x-m*(if 1<x then 1 else 0)+2*(if 1<x then max 0 (m-x) else 0) := by
    by_cases h : x≤1
    · simp [shoulderRound,h,not_lt_of_ge h,abs_of_nonneg x0]
    · have h1 := lt_of_not_ge h
      simp only [shoulderRound,h,h1,if_true,if_false,mul_one]
      rcases le_total x m with w|w
      · rw [abs_of_nonpos (sub_nonpos.mpr w),max_eq_right (sub_nonneg.mpr w)]
        ring
      · rw [abs_of_nonneg (sub_nonneg.mpr w),max_eq_left (sub_nonpos.mpr w),mul_zero,add_zero]
  have E := Finset.sum_congr (show (Finset.univ : Finset (Fin n))=Finset.univ from rfl)
    (fun i _ => congrArg (fun v : ℝ => Y.p i*v) (P (Y.x i) (Y.xp i)))
  simp only [mul_add,mul_sub,mul_left_comm (Y.p _),Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ←Finset.mul_sum] at E
  change lawTest Y (fun x => |x-shoulderRound m x|)=mu Y-m*tailProbability Y 1+2*shoulderShortfall Y m at E
  simpa only [my] using E

theorem unit_middle_test {n : ℕ} (Y : Law n) (my : mu Y=1) {m : ℝ} (hm : 0≤m)
    (f : ℝ → ℝ) (hf : ∀ s t, |f s-f t|≤|s-t|) :
    |lawTest Y f-((stop Y 1-1)*f 0+(2-stop Y 1)*f m)| ≤
      1-m*(2-stop Y 1)+2*m*coldMean Y+2*shoulderShortfall Y m := by
  let g := fun x => f (shoulderRound m x)
  have D := law_test_difference Y f g (fun x => |x-shoulderRound m x|) (fun x _ => hf x _)
  rw [unit_shoulder_round_error Y my m hm] at D
  have G : lawTest Y g=f 0+(f m-f 0)*tailProbability Y 1 := by
    have H (x : ℝ) : g x=f 0+(f m-f 0)*(if 1<x then 1 else 0) := by
      by_cases h : 1<x <;> simp [g,shoulderRound,h,not_le_of_gt,le_of_not_gt]
    unfold lawTest
    simp only [H,mul_add,mul_left_comm (Y.p _),Finset.sum_add_distrib,←Finset.mul_sum,tailProbability]
    rw [←Finset.sum_mul,Y.mass,one_mul]
  have Q := unit_tail_one_cold Y my
  have J : lawTest Y g-((stop Y 1-1)*f 0+(2-stop Y 1)*f m)=(f 0-f m)*coldMean Y := by
    rw [G,show tailProbability Y 1=2-stop Y 1-coldMean Y by linarith only [Q]]
    ring
  have F : |f 0-f m|≤m := by
    have H := hf 0 m
    rwa [zero_sub,abs_neg,abs_of_nonneg hm] at H
  calc
    _ = |(lawTest Y f-lawTest Y g)+(lawTest Y g-((stop Y 1-1)*f 0+(2-stop Y 1)*f m))| := by congr 1 <;> ring
    _ ≤ |lawTest Y f-lawTest Y g|+|lawTest Y g-((stop Y 1-1)*f 0+(2-stop Y 1)*f m)| := abs_add_le _ _
    _ ≤ _ := by
      rw [J,abs_mul,abs_of_nonneg (coldMean_nonneg Y)]
      rw [show tailProbability Y 1=2-stop Y 1-coldMean Y by linarith only [Q]] at D
      linarith only [D,mul_le_mul_of_nonneg_right F (coldMean_nonneg Y)]

#print axioms unit_shoulder_round_error
#print axioms unit_middle_test
end
end OrderValue
