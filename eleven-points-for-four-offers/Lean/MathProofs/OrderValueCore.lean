import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OrderValue
open scoped BigOperators
open Finset
noncomputable section

structure Law (n : ℕ) where
  p : Fin n→ℝ
  x : Fin n→ℝ
  pp : ∀ i,0≤p i
  xp : ∀ i,0≤x i
  mass : ∑ i,p i=1

def mu {n : ℕ} (X : Law n) := ∑ i,X.p i*X.x i
def stop {n : ℕ} (X : Law n) (t : ℝ) := ∑ i,X.p i*max (X.x i) t

theorem mu_nonneg {n : ℕ} (X : Law n) : 0≤mu X :=
  sum_nonneg fun i _=>mul_nonneg (X.pp i) (X.xp i)

theorem stop_ge_mu {n : ℕ} (X : Law n) (t : ℝ) : mu X≤stop X t :=
  sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (le_max_left _ _) (X.pp i)

theorem stop_mono {n : ℕ} (X : Law n) : Monotone (stop X) := by
  intro a b hab
  exact sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (max_le_max_left _ hab) (X.pp i)

theorem stop_ge_level {n : ℕ} (X : Law n) (t : ℝ) : t≤stop X t := by
  have H : (∑ i,X.p i*t)≤stop X t :=
    sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (le_max_right _ _) (X.pp i)
  rwa [←sum_mul,X.mass,one_mul] at H

theorem stop_le_mean_plus {n : ℕ} (X : Law n) (t : ℝ) (ht : 0≤t) :
    stop X t≤mu X+t := by
  have H : stop X t≤∑ i,X.p i*(X.x i+t) := sum_le_sum fun i _=>
    mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right ht) (le_add_of_nonneg_left (X.xp i))) (X.pp i)
  simp only [mul_add,sum_add_distrib,←sum_mul,X.mass,one_mul] at H
  exact H

theorem put_scale_point (a b z : ℝ) (ha : 0≤a) (hab : a≤b) (hz : 0≤z) :
    b*(max z a-z)≤a*(max z b-z) := by
  by_cases h : z≤a
  · rw [max_eq_right h,max_eq_right (h.trans hab)]
    nlinarith only [mul_nonneg hz (sub_nonneg.mpr hab)]
  · rw [max_eq_left (le_of_not_ge h),sub_self,mul_zero]
    exact mul_nonneg ha (sub_nonneg.mpr (le_max_left z b))

theorem put_scale {n : ℕ} (X : Law n) (a b : ℝ) (ha : 0≤a) (hab : a≤b) :
    b*(stop X a-mu X)≤a*(stop X b-mu X) := by
  have H (q t : ℝ) : q*(stop X t-mu X)=∑ i,X.p i*(q*(max (X.x i) t-X.x i)) := by
    unfold stop mu
    rw [←sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun i _=>by ring
  rw [H,H]
  exact sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (put_scale_point a b (X.x i) ha hab (X.xp i)) (X.pp i)

def oneStep {n : ℕ} (X : Law n) (t : ℝ) (keep : Fin n→Bool) :=
  ∑ i,X.p i*(if keep i then X.x i else t)

theorem bellman_stage {n : ℕ} (X : Law n) (t : ℝ) :
    (∀ keep,oneStep X t keep≤stop X t) ∧ ∃ keep,oneStep X t keep=stop X t := by
  classical
  constructor
  · intro k
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (X.pp i)
    cases h : k i <;> simp [h,le_max_left,le_max_right]
  · refine ⟨fun i=>decide (t≤X.x i),sum_congr rfl ?_⟩
    intro i _
    by_cases h : t≤X.x i
    · simp [h,max_eq_left h]
    · simp [h,max_eq_right (le_of_not_ge h)]

def hOther {n : ℕ} (X : Law n) (a b : ℝ) :=
  ((max b (mu X)+stop X b)/2+stop X b)/3

def hidden {n : ℕ} (X : Law n) (a b : ℝ) :=
  hOther X a b+max b ((max a (mu X)+stop X a)/2)/3

def revealed {n : ℕ} (X : Law n) (a b : ℝ) :=
  hOther X a b+(max b (max a (mu X))+max b (stop X a))/6

-- The first label is uniform. For a-first, both suffixes have value ≥ b ≥ a;
-- for random-first, either suffix has value b. Only b-first can pay for the disclosure.
theorem revealed_ge_hidden {n : ℕ} (X : Law n) (a b : ℝ) : hidden X a b≤revealed X a b := by
  unfold hidden revealed
  have h1 := le_max_left b (max a (mu X))
  have h2 := le_max_left b (stop X a)
  have h3 := le_max_right b (max a (mu X))
  have h4 := le_max_right b (stop X a)
  rcases max_cases b ((max a (mu X)+stop X a)/2) with ⟨E,_⟩|⟨E,_⟩ <;>
    rw [E] <;> linarith only [h1,h2,h3,h4]

theorem hidden_sharp_lower {n : ℕ} (X : Law n) (a b : ℝ) (ha : 0≤a) (hab : a≤b) :
    (24:ℝ)*revealed X a b≤25*hidden X a b := by
  let m := mu X
  let A := max a m
  let B := stop X a
  let C := stop X b
  have hm : 0≤m := mu_nonneg X
  have hAa : a≤A := le_max_left _ _
  have hAm : m≤A := le_max_right _ _
  have hA0 : 0≤A := ha.trans hAa
  have hAB : A≤B := max_le (stop_ge_level X _) (stop_ge_mu X _)
  have hBA : B≤2*A := by
    have Hb := stop_le_mean_plus X a ha
    change B≤m+a at Hb
    linarith only [Hb,hAa,hAm]
  have hBC : B≤C := stop_mono X hab
  have hC0 : 0≤C := hA0.trans (hAB.trans hBC)
  have hb0 : 0≤b := ha.trans hab
  change (24:ℝ)*(hOther X a b+(max b A+max b B)/6)≤
    25*(hOther X a b+max b ((A+B)/2)/3)
  by_cases H : b≤A
  · rw [max_eq_right H,max_eq_right (H.trans hAB),max_eq_right (by linarith : b≤(A+B)/2)]
    have Hp : 0≤hOther X a b := by unfold hOther; change 0≤((max b m+C)/2+C)/3; positivity
    linarith only [Hp,hA0,hAB]
  by_cases I : B≤b
  · rw [max_eq_left (hAB.trans I),max_eq_left I,max_eq_left (by linarith : (A+B)/2≤b)]
    have Hp : 0≤hOther X a b := by unfold hOther; change 0≤((max b m+C)/2+C)/3; positivity
    linarith only [Hp,hb0]
  have hAb : A≤b := le_of_not_ge H
  have hbB : b≤B := le_of_not_ge I
  have hA : 0<A := by linarith only [hA0,hAB,hBA,lt_of_not_ge H,lt_of_not_ge I]
  let x := b-A
  let d := B-A
  let z := min x (d-x)
  have hx : 0≤x := sub_nonneg.mpr hAb
  have hd : 0≤d := sub_nonneg.mpr hAB
  have hZ : 0≤z := le_min hx (by dsimp [d,x]; linarith)
  have hzx : z≤x := min_le_left _ _
  have hzd : z≤d-x := min_le_right _ _
  have hhalf : 2*z≤A := by dsimp [d] at hzd; linarith only [hzx,hzd,hBA]
  have h2zd : 2*z≤d := by linarith only [hzx,hzd]
  have hP := put_scale X a b ha hab
  change b*(B-m)≤a*(C-m) at hP
  have hZ1 := mul_nonneg (sub_nonneg.mpr hAa) (sub_nonneg.mpr hBC)
  have hZ2 : x≤b-a := by dsimp [x]; linarith only [hAa]
  have hZ3 : d≤B-m := by dsimp [d]; linarith only [hAm]
  have hZ4 := mul_le_mul hZ2 hZ3 hd (sub_nonneg.mpr hab)
  have hL : x*d≤A*(C-B) := by nlinarith only [hP,hZ1,hZ4]
  have hZ5 := mul_le_mul hzx h2zd (by positivity : 0≤2*z) hx
  have hFac := mul_nonneg (sub_nonneg.mpr hhalf)
    (show 0≤3*A-(3/2:ℝ)*z by linarith only [hhalf,hA0])
  have R : 0≤A*(3*A+x+2*d-(25/2:ℝ)*z)+3/2*(x*d) := by
    have H1 := mul_nonneg hA0 (sub_nonneg.mpr hzx)
    have H2 := mul_nonneg hA0 (sub_nonneg.mpr h2zd)
    nlinarith only [hFac,H1,H2,hZ5]
  have Q : (25/2:ℝ)*z≤b+B/2+3/2*C := by
    apply le_of_mul_le_mul_left _ hA
    dsimp [x,d] at R hL
    nlinarith only [R,hL]
  unfold hOther
  change (24:ℝ)*(((max b m+C)/2+C)/3+(max b A+max b B)/6)≤
      25*(((max b m+C)/2+C)/3+max b ((A+B)/2)/3)
  rw [max_eq_left (hAm.trans hAb),max_eq_left hAb,max_eq_right hbB]
  by_cases E : b≤(A+B)/2
  · rw [max_eq_right E]
    have E' : x≤d-x := by dsimp [x,d]; linarith
    have Z : z=b-A := min_eq_left E'
    rw [Z] at Q
    linarith only [Q]
  · rw [max_eq_left (le_of_not_ge E)]
    have E' : d-x≤x := by dsimp [x,d]; linarith
    have Z : z=B-b := by rw [show z=min x (d-x) from rfl,min_eq_right E']; dsimp [x,d]; ring
    rw [Z] at Q
    linarith only [Q]

#print axioms bellman_stage
#print axioms hidden_sharp_lower
end
end OrderValue
