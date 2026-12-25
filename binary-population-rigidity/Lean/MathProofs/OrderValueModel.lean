import MathProofs.OrderValueCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace OrderValue
open scoped BigOperators
noncomputable section

-- These are nested optimal stopping values on the six fixed label orders.
-- Encoding all six separately avoids confusing revealed order with free order.
def revealedFromBellman {n : ℕ} (X : Law n) (a b : ℝ) :=
  (max a (max b (mu X))+max a (stop X b)+
    max b (max a (mu X))+max b (stop X a)+
    stop X (max a b)+stop X (max b a))/6

def hiddenFromBellman {n : ℕ} (X : Law n) (a b : ℝ) :=
  (max a ((max b (mu X)+stop X b)/2)+
    max b ((max a (mu X)+stop X a)/2)+
    stop X ((max a b+max b a)/2))/3

theorem model_revealed {n : ℕ} (X : Law n) (a b : ℝ) (h : a≤b) :
    revealedFromBellman X a b=revealed X a b := by
  unfold revealedFromBellman revealed hOther
  rw [max_eq_right h,max_eq_left h,
    max_eq_right (h.trans (le_max_left b (mu X))),
    max_eq_right (h.trans (stop_ge_level X b))]
  ring

theorem model_hidden {n : ℕ} (X : Law n) (a b : ℝ) (h : a≤b) :
    hiddenFromBellman X a b=hidden X a b := by
  have HB : a≤(max b (mu X)+stop X b)/2 := by
    linarith only [h,le_max_left b (mu X),stop_ge_level X b]
  unfold hiddenFromBellman hidden hOther
  rw [max_eq_right h,max_eq_left h,max_eq_right HB]
  rw [show (b+b)/2=b by ring]
  ring

theorem hidden_model_lower {n : ℕ} (X : Law n) (a b : ℝ) (ha : 0≤a) (h : a≤b) :
    (24:ℝ)*revealedFromBellman X a b≤25*hiddenFromBellman X a b := by
  rw [model_revealed X a b h,model_hidden X a b h]
  exact hidden_sharp_lower X a b ha h

def spike (p : ℝ) (hp : 0<p) (hP : p≤1) : Law 2 where
  p := Fin.cases (1-p) (fun _=>p)
  x := Fin.cases 0 (fun _=>1/p)
  pp := Fin.cases (sub_nonneg.mpr hP) (fun _=>hp.le)
  xp := Fin.cases le_rfl (fun _=>div_nonneg zero_le_one hp.le)
  mass := by rw [Fin.sum_univ_two]; change (1-p)+p=1; ring

theorem spike_mean (p : ℝ) (hp : 0<p) (hP : p≤1) : mu (spike p hp hP)=1 := by
  unfold mu
  rw [Fin.sum_univ_two]
  change (1-p)*0+p*(1/p)=1
  rw [mul_zero,zero_add,←mul_div_assoc,mul_one,div_self hp.ne']

theorem spike_stop (p : ℝ) (hp : 0<p) (hP : p≤1) (t : ℝ) (ht : 0≤t) (hT : t≤1/p) :
    stop (spike p hp hP) t=1+(1-p)*t := by
  unfold stop
  rw [Fin.sum_univ_two]
  change (1-p)*max 0 t+p*max (1/p) t=_
  rw [max_eq_right ht,max_eq_left hT,←mul_div_assoc,mul_one,div_self hp.ne']
  ring

theorem explicit_sharp_family (p : ℝ) (hp : 0<p) (hP : p≤1/2) :
    let X := spike p hp (hP.trans (by norm_num))
    hiddenFromBellman X 1 (3/2)=2-3*p/4 ∧
    revealedFromBellman X 1 (3/2)=(25-11*p)/12 := by
  let X := spike p hp (hP.trans (by norm_num))
  have hb : (3/2:ℝ)≤1/p := by
    apply (le_div_iff₀ hp).mpr
    linarith only [hP]
  have E := spike_mean p hp (hP.trans (by norm_num))
  have A := spike_stop p hp (hP.trans (by norm_num)) 1 (by norm_num) ((show (1:ℝ)≤3/2 by norm_num).trans hb)
  have B := spike_stop p hp (hP.trans (by norm_num)) (3/2) (by norm_num) hb
  change hiddenFromBellman X 1 (3/2)=_ ∧ revealedFromBellman X 1 (3/2)=_
  rw [model_revealed X _ _ (by norm_num),model_hidden X _ _ (by norm_num)]
  unfold revealed hidden hOther
  change mu X=1 at E
  change stop X 1=1+(1-p)*1 at A
  change stop X (3/2)=1+(1-p)*(3/2) at B
  rw [E,A,B,max_eq_left (by norm_num : (1:ℝ)≤3/2),max_self]
  have hMid : ((1:ℝ)+(1+(1-p)*1))/2≤3/2 := by linarith
  have hTop : (3/2:ℝ)≤1+(1-p)*1 := by linarith
  rw [max_eq_left hMid,max_eq_right hTop]
  constructor <;> norm_num <;> ring

theorem price_exact :
    (∀ {n : ℕ} (X : Law n) (a b : ℝ),0≤a → a≤b →
      (24/25:ℝ)*revealedFromBellman X a b≤hiddenFromBellman X a b) ∧
    (∀ ε : ℝ,0<ε → ∃ X : Law 2, 0<revealedFromBellman X 1 (3/2) ∧
      hiddenFromBellman X 1 (3/2)<((24/25:ℝ)+ε)*revealedFromBellman X 1 (3/2)) := by
  constructor
  · intro n X a b ha h
    linarith only [hidden_model_lower X a b ha h]
  · intro ε hε
    let p := min (1/4:ℝ) ε
    have hp : 0<p := lt_min (by norm_num) hε
    have hp4 : p≤1/4 := min_le_left _ _
    have hpε : p≤ε := min_le_right _ _
    have hp2 : p≤1/2 := by linarith
    refine ⟨spike p hp (hp2.trans (by norm_num)),?_⟩
    obtain ⟨H,R⟩ := explicit_sharp_family p hp hp2
    rw [H,R]
    constructor
    · linarith
    · have P := mul_pos hε (show 0<(25-11*p)/12-1 by linarith only [hp4])
      nlinarith only [P,hpε,hε]

#print axioms model_revealed
#print axioms model_hidden
#print axioms hidden_model_lower
#print axioms price_exact
end
end OrderValue
