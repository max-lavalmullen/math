import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! The two-point EVI inequality in section 5. This is a consequence
of the integrated EVI, not an existence theorem for the entropy flow. -/
open MeasureTheory Set Filter
open scoped Interval
namespace WassersteinHarmonicMapUniqueness
noncomputable section

def IntegratedEVI {X : Type*} (cost : X → X → ℝ)
    (E : X → ℝ) (S : ℝ → X → X) : Prop :=
  ∀ x y : X, ∀ ⦃r s : ℝ⦄, 0 ≤ r → r ≤ s →
    IntervalIntegrable (fun t ↦ E (S t x)) volume r s ∧
    cost (S s x) y / 2 + (∫ t in r..s, E (S t x)-E y) ≤ cost (S r x) y / 2

theorem integrated_evi_two_point {X : Type*} {cost : X → X → ℝ}
    (symm : ∀ x y, cost x y = cost y x) {E : X → ℝ} {S : ℝ → X → X}
    (h : IntegratedEVI cost E S)
    (contr : ∀ x y : X, ∀ r ≥ 0, cost (S r x) (S r y) ≤ cost x y)
    (dec : ∀ x : X, AntitoneOn (fun t ↦ E (S t x)) (Ici 0))
    (x y : X) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    cost (S s x) (S r y)/2 + (s-r)*(E (S s x)-E (S r y)) ≤ cost x y/2 := by
  have ordered (a b : X) (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) :
      cost (S v a) (S u b)/2 + (v-u)*(E (S v a)-E (S u b)) ≤ cost a b/2 := by
    obtain ⟨iE,I⟩ := h a (S u b) hu huv
    have B : (v-u)*(E (S v a)-E (S u b)) ≤ ∫ t in u..v, E (S t a)-E (S u b) := by
      have M := intervalIntegral.integral_mono_on huv
        (intervalIntegrable_const (c:=E (S v a)-E (S u b)))
        (iE.sub intervalIntegrable_const) (fun t ht ↦
          sub_le_sub_right (dec a (hu.trans ht.1) (hu.trans huv) ht.2) _)
      simpa only [intervalIntegral.integral_const,smul_eq_mul] using M
    exact ((add_le_add_left B _).trans I).trans (div_le_div_of_nonneg_right (contr a b u hu) (by norm_num))
  rcases le_total r s with h | h
  · exact ordered x y r s hr h
  · have A := ordered y x s r hs h
    rw [symm (S r y) (S s x), symm y x] at A
    convert A using 1 <;> ring

theorem integrated_evi_two_point_shift {X : Type*} {cost : X → X → ℝ}
    (symm : ∀ x y, cost x y = cost y x) {E : X → ℝ} {S : ℝ → X → X}
    (h : IntegratedEVI cost E S)
    (contr : ∀ x y : X, ∀ r ≥ 0, cost (S r x) (S r y) ≤ cost x y)
    (dec : ∀ x : X, AntitoneOn (fun t ↦ E (S t x)) (Ici 0))
    (x y : X) {δ a b : ℝ} (ha : 0 ≤ δ+a) (hb : 0 ≤ δ+b) :
    cost (S (δ+a) x) (S (δ+b) y)/2 + (a-b)*(E (S (δ+a) x)-E (S (δ+b) y)) ≤ cost x y/2 := by
  simpa only [add_sub_add_left_eq_sub] using integrated_evi_two_point symm h contr dec x y hb ha

#print axioms integrated_evi_two_point
#print axioms integrated_evi_two_point_shift
end
end WassersteinHarmonicMapUniqueness
