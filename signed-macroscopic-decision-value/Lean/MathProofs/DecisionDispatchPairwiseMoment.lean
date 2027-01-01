import Mathlib.Tactic
namespace DecisionDispatch
open Finset
noncomputable section

/-- The exact affine majorant of sqrt on a support with no magnitudes between a and b. -/
theorem gap_chord (a b z : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hz : |z| ≤ a ∨ b ≤ |z|) :
    |z| ≤ (z^2+a*b)/(a+b) := by
  have pos : 0<a+b:=by linarith
  apply (le_div_iff₀ pos).2
  have H : 0≤(|z|-a)*(|z|-b) := by
    rcases hz with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · exact mul_nonneg (by linarith) (by linarith)
  nlinarith [sq_abs z]

theorem finite_gap_bound {Ω:Type} [Fintype Ω] (p s:Ω→ℝ)
    (pn:∀ x,0≤p x) (ps:∑ x,p x=1) (a b n:ℝ)
    (ha:0≤a) (hab:a<b) (hs:∀ x,|s x|≤a∨b≤|s x|)
    (hn:∑ x,p x*(s x)^2=n) :
    (∑ x,p x*|s x|)≤(n+a*b)/(a+b) := by
  calc
    _ ≤ ∑ x,p x*((s x)^2+a*b)/(a+b) := by
      apply sum_le_sum;intro x _
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (gap_chord a b (s x) ha hab (hs x)) (pn x)
    _ = _ := by
      rw [←sum_div]
      simp_rw [mul_add]
      rw [sum_add_distrib,hn,←sum_mul,ps,one_mul]

/-- No independence is needed beyond the second moments of the weighted signs. -/
theorem pairwise_sum_second {Ω J : Type} [Fintype Ω] [Fintype J] [DecidableEq J]
    (p:Ω→ℝ) (X:Ω→J→ℝ) (w:J→ℝ)
    (hc:∀ i j,(∑ x,p x*X x i*X x j)=if i=j then 1 else 0) :
    (∑ x,p x*(∑ i,w i*X x i)^2)=∑ i,(w i)^2 := by
  calc
    _ = ∑ x:Ω,∑ i:J,∑ j:J,(w i*w j)*(p x*X x i*X x j) := by
      apply sum_congr rfl;intro x _
      rw [pow_two,sum_mul,mul_sum]
      simp_rw [mul_sum]
      apply sum_congr rfl;intro i _
      apply sum_congr rfl;intro j _;ring
    _ = ∑ i:J,∑ j:J,(w i*w j)*∑ x:Ω,p x*X x i*X x j := by
      rw [sum_comm]
      apply sum_congr rfl;intro i _
      rw [sum_comm]
      apply sum_congr rfl;intro j _
      rw [mul_sum]
    _ = _ := by
      simp_rw [hc,mul_ite,mul_zero,mul_one]
      apply sum_congr rfl;intro i _
      rw [sum_eq_single i]
      · simp [pow_two]
      · intro j _ h;simp [Ne.symm h]
      · simp

theorem exact_two_magnitude {Ω:Type} [Fintype Ω] (p s:Ω→ℝ)
    (ps:∑ x,p x=1) (a b n:ℝ) (ha:0≤a) (hab:a<b)
    (hs:∀ x,|s x|=a∨|s x|=b)
    (hn:∑ x,p x*(s x)^2=n) :
    (∑ x,p x*|s x|)=(n+a*b)/(a+b) := by
  have H (x:Ω) : |s x|=((s x)^2+a*b)/(a+b) := by
    have pos : 0<a+b:=by linarith
    apply (eq_div_iff pos.ne').2
    have E:=sq_abs (s x)
    rcases hs x with h|h <;> rw [h] at E ⊢ <;> nlinarith
  simp_rw [H,←mul_div_assoc]
  rw [←sum_div]
  simp_rw [mul_add]
  rw [sum_add_distrib,hn,←sum_mul,ps,one_mul]

#print axioms gap_chord
#print axioms finite_gap_bound
#print axioms pairwise_sum_second
#print axioms exact_two_magnitude
end
end DecisionDispatch
