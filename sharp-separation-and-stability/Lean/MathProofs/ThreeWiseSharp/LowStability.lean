import MathProofs.ThreeWiseEquality.ExactEquality
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace ThreeWiseStability

def low (a b c d : ℝ) : ℝ :=
  1 - (1-a)*(1-b)*(1-c)*(1-d) + a*b*c*d

theorem centeredIdentity (m a b c d : ℝ) (hs : a+b+c+d=0) :
    low (m+a) (m+b) (m+c) (m+d) - low m m m m =
      (1/2-m)*(a^2+b^2+c^2+d^2) + (a^3+b^3+c^3+d^3)/3 := by
  have hd : d = -a-b-c := by linarith
  rw [hd]
  unfold low
  ring

theorem centeredLower (m a b c d : ℝ) (hs : a+b+c+d=0)
    (hm : m ≤ 1/4) (ha : -m ≤ a) (hb : -m ≤ b) (hc : -m ≤ c)
    (hd : -m ≤ d) :
    (a^2+b^2+c^2+d^2)/6 ≤
      low (m+a) (m+b) (m+c) (m+d) - low m m m m := by
  rw [centeredIdentity m a b c d hs]
  have hsum := add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (show 0 ≤ a+m by linarith) (sq_nonneg a))
    (mul_nonneg (show 0 ≤ b+m by linarith) (sq_nonneg b)))
    (mul_nonneg (show 0 ≤ c+m by linarith) (sq_nonneg c)))
    (mul_nonneg (show 0 ≤ d+m by linarith) (sq_nonneg d))
  have hmargin := mul_nonneg (show 0 ≤ 1/4-m by linarith)
    (show 0 ≤ a^2+b^2+c^2+d^2 by positivity)
  nlinarith only [hsum, hmargin]

theorem lowTotalDoubleStability (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (ht : a+b+c+d ≤ 1) :
    let s := a+b+c+d
    let m := s/4
    s*(1-s)*(5-s)/16 + ((a-m)^2+(b-m)^2+(c-m)^2+(d-m)^2)/6
      ≤ low a b c d - 11/16*s := by
  dsimp only
  set s := a+b+c+d with hs
  set m := s/4 with hm
  have hsum : (a-m)+(b-m)+(c-m)+(d-m)=0 := by linarith
  have h := centeredLower m (a-m) (b-m) (c-m) (d-m) hsum
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [show m+(a-m)=a by ring, show m+(b-m)=b by ring,
    show m+(c-m)=c by ring, show m+(d-m)=d by ring] at h
  have hp : low m m m m - 11/16*s = s*(1-s)*(5-s)/16 := by
    rw [hm]; unfold low; ring
  linarith


theorem perturbation_exact (t : ℝ) :
    low (1/4+t) (1/4-t) (1/4) (1/4) - 11/16 = t^2/2 := by
  unfold low
  ring

theorem highTotal_gain (s z k q : ℝ) (hs : 1 ≤ s)
    (hz : (11/16:ℝ) ≤ z) (hz' : z ≤ 1) (hk : 0 ≤ k)
    (hstep : (s-1)/4 ≤ 1-k) (hq : z+(1-z)*(1-k) ≤ q) :
    (5/64:ℝ)*(s-1) ≤ q-11/16 ∧ z ≤ q := by
  have a := mul_nonneg (sub_nonneg.mpr hz) hk
  have b := mul_nonneg (sub_nonneg.mpr hz') (show 0 ≤ 1-k by linarith)
  constructor <;> nlinarith only [a, b, hstep, hq]

theorem rayDeficitControlsHit (D v w g H : ℝ)
    (hD : D < 1/80) (hv : 0 < v) (hg : 0 ≤ g)
    (hg' : g ≤ 80*D) (hcomp : w*v+g = 1)
    (hslack : w*H + g/80 ≤ D) (hH : 0 ≤ H) :
    H/v ≤ D/(1-80*D) := by
  have hden : 0 < 1-80*D := by linarith
  have hprod : 1-80*D ≤ w*v := by linarith
  have hh := mul_le_mul_of_nonneg_left hprod hH
  have hw : w*H ≤ D := by linarith
  have hh' := mul_le_mul_of_nonneg_right hw hv.le
  rw [div_le_div_iff₀ hv hden]
  nlinarith only [hh, hh']

/-- One coordinate at least the mean certifies a lower bound on added successes. -/
theorem coordinate_failure_drop (s x : ℝ) (hs : 1 < s) (hx : x ≤ 1)
    (hm : s/4 ≤ x) :
    (s-1)/4 ≤ 1-(1-x)/(1-x/s) := by
  have hsp : 0 < s := by linarith
  have hxs : x < s := by linarith
  have hr : 0 < 1-x/s := sub_pos.mpr ((div_lt_one hsp).mpr hxs)
  have hxp : 0 ≤ x := by linarith
  have hb : (s-1)/4 ≤ x/s*(s-1) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right ((le_div_iff₀ hsp).mpr (by linarith : 1/4*s ≤ x)) (by linarith : 0 ≤ s-1))
    ring_nf; rfl
  have hmul := mul_nonneg (by linarith : 0 ≤ (s-1)/4) (div_nonneg hxp hsp.le)
  have hid : x/s*s=x := div_mul_cancel₀ x hsp.ne'
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ hr]
  nlinarith only [hb, hmul, hid]

theorem offSingleton (s v emp many : ℝ)
    (he : emp + v = 1) (him : many ≤ s-v) :
    emp+many ≤ s+1-2*v := by linarith

#print axioms centeredLower
#print axioms lowTotalDoubleStability
#print axioms perturbation_exact
#print axioms highTotal_gain
#print axioms rayDeficitControlsHit
#print axioms coordinate_failure_drop
#print axioms offSingleton
end ThreeWiseStability

namespace MathProofs.ConcaveCoverage.Box
open scoped BigOperators
open Finset
open CorrelationGapAlmostIndependent
open CorrelationGapFinite (expect HasMarginals hit total)
noncomputable section

theorem best_full_low_stability {x : RV} {d : ℝ}
    (hx : ∀ i,0≤x i ∧ x i≤1) (hd : Best x d) (hs : total x≤1)
    (p : Unrestricted) (hp : HasMarginals p x) :
    let s := total x
    let m := s/4
    s*(1-s)*(5-s)/16 + (∑ i,(x i-m)^2)/6 +
      (11/16:ℝ)*(s-expect p (hit univ))
      ≤ expect (shift x d) (hit univ)-(11/16:ℝ)*expect p (hit univ) := by
  dsimp only
  rw [best_full_low_score hx hd hs]
  have hh : x 0 + x 1 + x 2 + x 3 ≤ 1 := by
    simpa [total,Fin.sum_univ_four] using hs
  have h := ThreeWiseStability.lowTotalDoubleStability (x 0) (x 1) (x 2) (x 3)
    (hx 0).1 (hx 1).1 (hx 2).1 (hx 3).1 hh
  simp only [total,Fin.sum_univ_four,ParityBalance.gapScore,Fin.prod_univ_four,ThreeWiseStability.low] at *
  linarith only [h]

def nearQuarter (t : ℝ) : RV := ![1/4+t,1/4-t,1/4,1/4]

theorem quarter_perturbation_score (t : ℝ) (ht₀ : -1/4≤t) (ht₁ : t≤1/4)
    (d : ℝ) (hd : Best (nearQuarter t) d) :
    expect (shift (nearQuarter t) d) (hit univ) - 11/16 = t^2/2 := by
  have hx : ∀ i,0≤nearQuarter t i ∧ nearQuarter t i≤1 := by
    intro i
    fin_cases i <;> simp [nearQuarter] <;> (try constructor) <;> norm_num <;> linarith
  have hs : total (nearQuarter t)≤1 := by
    simp [total,Fin.sum_univ_four,nearQuarter]
    linarith
  rw [best_full_low_score hx hd hs]
  simpa [ParityBalance.gapScore,Fin.prod_univ_four,ThreeWiseStability.low,nearQuarter] using
    ThreeWiseStability.perturbation_exact t


theorem best_full_high_stability {x : RV} {d : ℝ}
    (hx : ∀ i,0≤x i ∧ x i≤1) (hd : Best x d) (hs : 1<total x) :
    let y : RV := fun i => x i / total x
    (5/64:ℝ)*(total x-1) ≤ expect (shift x d) (hit univ)-11/16 ∧
      ((∑ i,(y i-1/4)^2)/6) ≤ expect (shift x d) (hit univ)-11/16 := by
  let y : RV := fun i => x i/total x
  let K := ∏ i,failureScale y x i
  have hxy (i : I) : y i ≤ x i ∧ x i ≤ 1 :=
    ⟨div_le_self (hx i).1 hs.le,(hx i).2⟩
  have hy (i : I) : 0≤y i ∧ y i≤1 :=
    ⟨div_nonneg (hx i).1 (by linarith), (hxy i).1.trans (hx i).2⟩
  have hys : total y=1 := by
    show (∑ i, x i/total x)=1
    rw [←Finset.sum_div]
    change total x/total x=1
    exact div_self (by linarith)
  obtain ⟨T,z,hT,hm,rfl,hiz,_⟩ := attaining_shift y hy (by decide)
  let b := CorrelationGapFinite.productLaw y T
  have hb : Best y b := ⟨T,hT,rfl,hm⟩
  have hp : IsAlmostIndependent y (shift y b) := hiz
  let v := expect (shift y b) (hit univ)
  have hv₀ : (11/16:ℝ) ≤ v := by
    have H := best_hit hy hb univ
    simpa [total,hys,show (∑ i : I,y i)=1 from hys] using H
  have hv₁ : v ≤ 1 := by
    change expect (shift y b) (hit univ) ≤ 1
    rw [expect_full_hit _ hp.1.mass]
    linarith only [hp.1.nonneg noneOn]
  have hvvar : (∑ i,(y i-1/4)^2)/6 ≤ v-11/16 := by
    have H := best_full_low_stability hy hb hys.le (shift y b) hp.1
    simp only [hys,sub_self,mul_zero,zero_mul,zero_div,zero_add] at H
    change _ ≤ expect (shift y b) (hit univ)-11/16
    linarith only [H]
  obtain ⟨q,hq,hqn,_⟩ := raise_marginals (shift y b) y x hp (by decide) hy hxy
  have hqscore : expect q (hit univ)=v+(1-v)*(1-K) := by
    rw [expect_full_hit _ hq.1.mass,hqn]
    unfold v K
    rw [expect_full_hit _ hp.1.mass]
    ring
  have hK₀ : 0≤K := prod_nonneg (fun i _ => (failureScale_spec y x hy hxy i).1)
  obtain ⟨j,hj⟩ : ∃ j, total x/4 ≤ x j := by
    by_contra! H
    have ha:=H (0:I)
    have hb:=H (1:I)
    have hc:=H (2:I)
    have hd:=H (3:I)
    simp only [total,Fin.sum_univ_four] at ha hb hc hd
    linarith only [ha,hb,hc,hd]
  have hKj : K ≤ failureScale y x j := by
    let F := (univ : Finset I).erase j
    have hf : ∏ i ∈ F,failureScale y x i ≤ 1 :=
      prod_le_one (fun i _ => (failureScale_spec y x hy hxy i).1)
        (fun i _ => (failureScale_spec y x hy hxy i).2.1)
    have he : (∏ i ∈ F,failureScale y x i)*failureScale y x j=K :=
      prod_erase_mul _ _ (mem_univ _)
    rw [←he]
    exact mul_le_of_le_one_left (failureScale_spec y x hy hxy j).1 hf
  have hstep : (total x-1)/4 ≤ 1-K := by
    have hyj : y j < 1 := (div_lt_one (by linarith)).mpr (by linarith [(hx j).2])
    have h := ThreeWiseStability.coordinate_failure_drop (total x) (x j) hs (hx j).2 hj
    have hscale : failureScale y x j=(1-x j)/(1-x j/total x) := by
      rw [failureScale,if_neg (ne_of_lt hyj)]
    rw [hscale] at hKj
    linarith only [h,hKj]
  have H := ThreeWiseStability.highTotal_gain (total x) v K (expect q (hit univ))
    hs.le hv₀ hv₁ hK₀ hstep hqscore.ge
  have hmax := best_maximizes_full_hit x hx d hd q hq
  exact ⟨H.1.trans (sub_le_sub_right hmax _), hvvar.trans (sub_le_sub_right (H.2.trans hmax) _)⟩

#print axioms best_full_low_stability
#print axioms quarter_perturbation_score
#print axioms best_full_high_stability
end
end MathProofs.ConcaveCoverage.Box
