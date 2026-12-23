import MathProofs.OrderValueShoulderLimitingAttainment
namespace OrderValue
open scoped BigOperators
open Finset
noncomputable section

def tailWeight {n : ℕ} (Y : Law n) : ℝ := ∑ i, if 1≤Y.x i then Y.p i else 0
def tailGain {n : ℕ} (Y : Law n) : ℝ := ∑ i,Y.p i*max 0 (Y.x i-1)
def tailTent {n : ℕ} (Y : Law n) (a : ℝ) : ℝ :=
  ∑ i,Y.p i*min (max 0 (Y.x i-1)) (max 0 (1+a-Y.x i))

lemma stop_one_tail {n : ℕ} (Y : Law n) : stop Y 1=1+tailGain Y := by
  have t (x : ℝ) : max x 1=1+max 0 (x-1) := by
    rcases le_total x 1 with h | h
    · rw [max_eq_right h,max_eq_left (sub_nonpos.mpr h),add_zero]
    · rw [max_eq_left h,max_eq_right (sub_nonneg.mpr h)]
      ring
  unfold stop tailGain
  simp only [t,mul_add,sum_add_distrib,mul_one,Y.mass]

lemma tail_summary {n : ℕ} (Y : Law n) (a : ℝ) (a0 : 0≤a) (a1 : a≤1) :
    let q := tailWeight Y
    let f := tailGain Y
    let d := tailTent Y a
    0≤q ∧ q≤1 ∧ 0≤d ∧ d≤f ∧ d≤q*a/2 ∧ q+f≤mu Y ∧
      (1-q)*a+q+f≤stop Y a := by
  dsimp only
  have Q0 : 0≤tailWeight Y := by
    apply sum_nonneg
    intro i _
    split_ifs <;> simp [Y.pp]
  have Q1 : tailWeight Y≤1 := by
    rw [←Y.mass]
    apply sum_le_sum
    intro i _
    split_ifs <;> simp [Y.pp]
  have D0 : 0≤tailTent Y a := sum_nonneg (fun i _ =>
    mul_nonneg (Y.pp i) (le_min (le_max_left _ _) (le_max_left _ _)))
  have Df : tailTent Y a≤tailGain Y := sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (min_le_left _ _) (Y.pp i))
  have Dq : tailTent Y a≤tailWeight Y*a/2 := by
    rw [mul_div_assoc,tailWeight,sum_mul]
    apply sum_le_sum
    intro i _
    split_ifs with hi
    · apply mul_le_mul_of_nonneg_left _ (Y.pp i)
      by_cases hh : Y.x i-1≤a/2
      · exact (min_le_left _ _).trans (max_le (by linarith only [a0]) hh)
      · exact (min_le_right _ _).trans (max_le (by linarith only [a0]) (by linarith only [hh]))
    · rw [zero_mul,max_eq_left (sub_nonpos.mpr (le_of_not_ge hi)),min_eq_left (le_max_left _ _),mul_zero]
  have QB : tailWeight Y+tailGain Y≤mu Y := by
    unfold tailWeight tailGain mu
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro i _
    split_ifs with hi
    · rw [max_eq_right (sub_nonneg.mpr hi)]
      ring_nf
      exact le_rfl
    · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge hi)),mul_zero,add_zero]
      exact mul_nonneg (Y.pp i) (Y.xp i)
  have QW : (1-tailWeight Y)*a+tailWeight Y+tailGain Y≤stop Y a := by
    have eq : (1-tailWeight Y)*a+tailWeight Y+tailGain Y=
        ∑ i, ((Y.p i*a-(if 1≤Y.x i then Y.p i else 0)*a)+(if 1≤Y.x i then Y.p i else 0)+
          Y.p i*max 0 (Y.x i-1)) := by
      simp only [sum_add_distrib,sum_sub_distrib,←sum_mul,Y.mass,one_mul,tailWeight,tailGain]
      ring
    rw [eq]
    apply sum_le_sum
    intro i _
    split_ifs with hi
    · rw [max_eq_right (sub_nonneg.mpr hi)]
      change _ ≤ Y.p i*max (Y.x i) a
      rw [max_eq_left (a1.trans hi)]
      ring_nf
      exact le_rfl
    · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge hi))]
      change _ ≤ Y.p i*max (Y.x i) a
      simpa only [zero_mul,mul_zero,sub_zero,add_zero] using
        mul_le_mul_of_nonneg_left (le_max_right (Y.x i) a) (Y.pp i)
  exact ⟨Q0,Q1,D0,Df,Dq,QB,QW⟩

lemma shoulder_mixture_tent {n : ℕ} (Y : Law n) {a : ℝ} (a0 : 0≤a) :
    stop Y 1+stop Y (1+a)-2*stop Y ((1+(1+a))/2)=tailTent Y a := by
  unfold stop tailTent
  rw [mul_sum,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have J := peak_jensen (c:=Y.x i) (x:=1+a) (y:=1) (by linarith only [a0])
  rw [max_comm (Y.x i) (1+a),max_comm (Y.x i) 1] at J
  calc
    _ = Y.p i*(max (1+a) (Y.x i)+max 1 (Y.x i)-2*max (Y.x i) ((1+a+1)/2)) := by
      rw [show (1+a+1)/2=(1+(1+a))/2 by ring,max_comm (1+a),max_comm (1:ℝ)]
      ring
    _ = _ := by
      rw [J,min_comm]

/-- The limiting guarantee holds for every finite nonnegative shoulder law of mean at most one. -/
theorem rare_limit_arbitrary_finite_shoulder {n : ℕ} (Y : Law n) {a : ℝ}
    (a0 : 0≤a) (a1 : a≤1) (b1 : mu Y≤1) :
    optRetain*rF (fun t=>t+a) (stop Y) (fun t=>max 1 t) ≤
      hF (fun t=>t+a) (stop Y) (fun t=>max 1 t) := by
  let q := tailWeight Y
  let f := tailGain Y
  let d := tailTent Y a
  let b := mu Y
  let w := stop Y a
  have hb : b≤1 := b1
  obtain ⟨q0,q1,d0,df,dq,qf,wf⟩ := tail_summary Y a a0 a1
  have wd : peakW a q b d≤w := max_le (stop_ge_mu Y a)
    (by change (1-q)*a+q+f≤w at wf; change d≤f at df; linarith only [wf,df])
  have ba : w≤a+b := by simpa only [add_comm] using stop_le_mean_plus Y a a0
  have b0 : stop Y 0=b := stop_zero_eq Y
  have dB : q+d≤b := by change q+f≤b at qf; change d≤f at df; linarith only [qf,df]
  have Yj : stop Y 1+stop Y (1+a)-2*stop Y ((1+(1+a))/2)=d :=
    shoulder_mixture_tent Y a0
  have Zj := peak_jensen (c:=1) ba
  have Fy : stop Y 1=1+f := stop_one_tail Y
  have Zh := max_le_max_left 1 (show (a+b+peakW a q b d)/2≤(a+b+w)/2 by linarith only [wd])
  have G := stop_ge_level Y ((1+(1+a))/2)
  have H : peakH a q b d≤3*hF (fun t=>t+a) (stop Y) (fun t=>max 1 t) := by
    unfold hF avgF pairF peakH
    simp only [zero_add,max_eq_left (zero_le_one : (0:ℝ)≤1),b0,max_eq_left a1,max_eq_left hb,Fy]
    rw [max_eq_left (sub_nonpos.mpr dq), show b+a=a+b by ring]
    change _ ≤ 3 * (((1+f+1)/2+a+stop Y ((1+(1+a))/2)+max 1 ((a+b+w)/2))/3)
    change d≤f at df
    linarith only [Zh,G,df]
  have D : 6*(rF (fun t=>t+a) (stop Y) (fun t=>max 1 t) -
      hF (fun t=>t+a) (stop Y) (fun t=>max 1 t))≤peakD a q b d := by
    unfold hF rF avgF pairF peakD
    simp only [zero_add,max_eq_left (zero_le_one : (0:ℝ)≤1),b0,max_eq_left a1,max_eq_left hb]
    rw [min_eq_left (by change d≤q*a/2 at dq; linarith only [dq] : d≤q*a-d),
      max_eq_right d0,show b+a=a+b by ring]
    have z := min_le_min_left (max 0 (a+b-1)) (max_le_max_left 0 (sub_le_sub_left wd 1))
    change _ ≤ d+min (max 0 (a+b-1)) (max 0 (1-peakW a q b d))
    dsimp [w] at Zj z
    linarith only [Yj,Zj,z]
  have L := peak_light a0 a1 q0 q1 d0 dq dB b1
  have W := (mul_le_mul_of_nonneg_left D opt_retention_bounds.1).trans
    (L.trans (mul_le_mul_of_nonneg_left H (by linarith only [opt_retention_bounds.2])))
  nlinarith only [W]

#print axioms rare_limit_arbitrary_finite_shoulder

#print axioms tail_summary
#print axioms shoulder_mixture_tent
end
end OrderValue
