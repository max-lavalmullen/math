import MathProofs.OrderValueSharpGlobal.Core.StrongEval
import MathProofs.OrderValueSharpGlobal.Core.SquareMargin
namespace SharpIntervals
open OrderValue

def dist (a : B) : ℤ := max 0 (max a.lo (-a.hi))

theorem dist_nonneg (a : B) : 0 ≤ dist a := le_max_left _ _
theorem abs_ge_dist {a : B} {x : ℝ} (H : Inside a x) : val (dist a) ≤ |x| := by
  have H' := (abs_sound H).1
  simpa only [absBox,dist] using H'

theorem val_nonneg {n : ℤ} (hn : 0 ≤ n) : 0 ≤ val n := by
  rw [← val_0]
  exact val_mon hn

def squareGood (a terms : B) : Bool :=
  decide (8*Q*terms.hi ≤ 14*(dist a)^2)

theorem candidate_margin_plus_cost
    {a d : ℝ} {D costs : B} (ha0 : 0 ≤ a) (ha1 : a < 2)
    (hD : Inside D (a-(8-(200-16*Real.sqrt 102)/217)/(16-9*((200-16*Real.sqrt 102)/217))))
    (hc : d ≤ val costs.hi) (ok : squareGood D costs = true) :
    let k := (200-16*Real.sqrt 102)/217
    (9*a^2*k - 16*a^2 - 2*a*k + 16*a - 24*k)/(4*(2-a)) + d ≤ 0 := by
  let k := (200-16*Real.sqrt 102)/217
  let x := a-(8-k)/(16-9*k)
  have H : val (dist D) ≤ |x| := abs_ge_dist hD
  have q := qpos
  have bound : (val (dist D))^2 ≤ x^2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (val_nonneg (dist_nonneg D)) H 2
  have O := of_decide_eq_true ok
  have O' : (8 : ℝ)*(Q : ℝ)*(costs.hi : ℝ) ≤ 14*((dist D : ℤ) : ℝ)^2 := by
    exact_mod_cast O
  have v : val costs.hi ≤ (14/8:ℝ)*(val (dist D))^2 := by
    have eL : val costs.hi = (8*(Q : ℝ)*(costs.hi : ℝ))/(8*(Q : ℝ)^2) := by
      unfold val
      field_simp [q.ne']
      <;> ring
    have eR : (14/8:ℝ)*(val (dist D))^2 =
        14*((dist D : ℤ) : ℝ)^2/(8*(Q : ℝ)^2) := by
      unfold val
      field_simp [q.ne']
      <;> ring
    rw [eL,eR]
    exact div_le_div_of_nonneg_right O' (by positivity)
  have bnd := candidate_baseline_margin ha0 ha1
  dsimp only at bnd ⊢
  have b' := mul_le_mul_of_nonneg_left bound (by norm_num : (0 : ℝ) ≤ 14/8)
  linarith only [bnd,b',hc,v]

#print axioms candidate_margin_plus_cost
end SharpIntervals
