import MathProofs.OrderValueManySure.ManySureRecurrence
namespace ManySure
open Finset
open scoped BigOperators
noncomputable section

def env (x k t : ℝ) : ℝ := max (1+x*t) (t+k)

theorem env_one (x k : ℝ) (hk : k≤x) : env x k 1=1+x := by
  unfold env
  rw [max_eq_left (by nlinarith),mul_one]

theorem env_last (x y k : ℝ) (hk : raw x y≤k) : env x k (1+y)=1+y+k := by
  unfold env
  rw [max_eq_right (by unfold raw at hk; nlinarith)]

theorem env_lip (x k : ℝ) (hx : x≤1) (s t : ℝ) (hst : s≤t) :
    env x k t≤env x k s+(t-s) := by
  unfold env
  apply max_le
  · have H := le_max_left (1+x*s) (s+k)
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hst)]
  · linarith [le_max_right (1+x*s) (s+k)]

theorem env_cutoff_eventual (x y k : ℝ) (hx : x≤1) (hy : 0≤y)
    (hk : raw x y<k) :
    ∃ J : ℕ, ∀ j≥J,env x k (cutoff j y)=cutoff j y+k := by
  have hp : 0<k-raw x y := sub_pos.mpr hk
  obtain ⟨J,hJ⟩:=exists_nat_gt ((1-x)*y/(k-raw x y))
  refine ⟨J,fun j hj=>?_⟩
  have hj' : (J:ℝ)≤j := by exact_mod_cast hj
  have hW : 0<weight j := by unfold weight; positivity
  have HE : (1-x)*y<(k-raw x y)*weight j := by
    have H := (div_lt_iff₀ hp).1 hJ
    unfold weight
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hj')]
  have HH := (div_lt_iff₀ hW).2 HE
  have E : 1+x*cutoff j y-cutoff j y=raw x y+(1-x)*y/weight j := by
    unfold cutoff raw weight
    field_simp
    <;> ring
  unfold env
  rw [max_eq_right]
  linarith

def err (x y ka kb : ℝ) (j : ℕ) :=
  x+y-weight j*(env x ka (1+y)+env y kb (1+x)-
    (env x ka (cutoff j y)+env y kb (cutoff j x)))

theorem err_eventual_zero (x y ka kb : ℝ) (hx : 0≤x) (hy : 0≤y)
    (hx' : x≤1) (hy' : y≤1) (ha : raw x y<ka) (hb : raw y x<kb) :
    ∃ J : ℕ, ∀ j≥J,err x y ka kb j=0 := by
  obtain ⟨i,hi⟩ := env_cutoff_eventual x y ka hx' hy ha
  obtain ⟨k,hk⟩ := env_cutoff_eventual y x kb hy' hx hb
  refine ⟨max i k,fun j hj=>?_⟩
  unfold err
  rw [env_last x y ka ha.le,env_last y x kb hb.le,
    hi j ((le_max_left _ _).trans hj),hk j ((le_max_right _ _).trans hj)]
  unfold cutoff weight
  field_simp
  <;> ring

theorem err_sum_stable (x y ka kb : ℝ) (J m : ℕ) (hJ : J≤m)
    (h : ∀ j≥J,err x y ka kb j=0) :
    (∑ j∈range m,err x y ka kb j)=∑ j∈range J,err x y ka kb j := by
  symm
  apply sum_subset (range_mono hJ)
  intro j hj hn
  exact h j (by simpa only [mem_range,not_lt] using hn)

theorem loss_identity (m : ℕ) (x y ka kb : ℝ) (ha : raw x y≤ka) (hb : raw y x≤kb) :
    ((m:ℝ)+1)*rn m (env x ka) (env y kb) x y-
      hn m (env x ka) (env y kb) x y =
      (m:ℝ)*(x+y-ka-kb)-(∑ j∈range m,err x y ka kb j) := by
  unfold rn hn err
  simp only [sum_sub_distrib,mul_sub,←sum_mul,sum_const,card_range,nsmul_eq_mul]
  rw [sum_weight,env_last x y ka ha,env_last y x kb hb]
  ring

theorem asymptotic_exact_formula (x y ka kb : ℝ) (hx : 0≤x) (hy : 0≤y)
    (hx' : x≤1) (hy' : y≤1) (ha : raw x y<ka) (hb : raw y x<kb) :
    ∃ J : ℕ, ∃ E : ℝ, ∀ m≥J,
      ((m:ℝ)+1)*rn m (env x ka) (env y kb) x y-
        hn m (env x ka) (env y kb) x y = (m:ℝ)*(x+y-ka-kb)-E := by
  obtain ⟨J,hJ⟩ := err_eventual_zero x y ka kb hx hy hx' hy' ha hb
  refine ⟨J,∑ j∈range J,err x y ka kb j,fun m hm=>?_⟩
  rw [loss_identity m x y ka kb ha.le hb.le,err_sum_stable x y ka kb J m hm hJ]

#print axioms env_cutoff_eventual
#print axioms asymptotic_exact_formula
end
end ManySure
