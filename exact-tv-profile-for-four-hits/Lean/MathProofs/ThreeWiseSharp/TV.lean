import MathProofs.ThreeWiseSharp.MixtureStability
import MathProofs.ThreeWiseSharp.SupportStability
import MathProofs.ThreeWiseSharp.AbsGeometry

namespace MathProofs.ConcaveCoverage.Box
open scoped BigOperators
open Finset
open CorrelationGapAlmostIndependent
open CorrelationGapFinite (expect HasMarginals hit total)
noncomputable section

theorem absolute_marginal_geometry (x : RV) (hx : ∀ i,0≤x i)
    (E : ℝ)
    (h : (if total x≤1 then ∑ i,(x i-total x/4)^2
      else ∑ i,(x i/total x-1/4)^2) ≤ E) :
    (∑ i,|x i-1/4|)/2 ≤ |total x-1|/2+Real.sqrt E := by
  by_cases hs : total x≤1
  · rw [if_pos hs] at h
    let y (i : I) := x i-total x/4+1/4
    have H := ThreeWiseStability.sum_abs_shift_bound x y
    have h₁ : (∑ i,|x i-y i|)=|total x-1| := by
      have he (i : I) : x i-y i=(total x-1)/4 := by unfold y; ring
      simp [he,abs_div,Fin.sum_univ_four]
      ring
    have h₂ : (∑ i,(y i-1/4)^2)≤E := by
      have he (i : I) : y i-1/4=x i-total x/4 := by unfold y; ring
      simpa only [he] using h
    rw [h₁] at H
    exact H.trans (add_le_add_left (Real.sqrt_le_sqrt h₂) _)
  · rw [if_neg hs] at h
    let y (i : I) := x i/total x
    have hy : (∑ i,y i)=1 := by
      simp only [y,←sum_div]
      change total x/total x=1
      exact div_self (by linarith)
    have H := ThreeWiseStability.sum_abs_shift_bound x y
    have h₁ : (∑ i,|x i-y i|)=|total x-1| := by
      have he (i : I) : 0≤x i-y i :=
        sub_nonneg.mpr (div_le_self (hx i) (le_of_not_ge hs))
      simp_rw [abs_of_nonneg (he _),sum_sub_distrib,hy,abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hs))]
      rfl
    rw [h₁] at H
    exact H.trans (add_le_add_left (Real.sqrt_le_sqrt h) _)

theorem normalized_ray_total_variation (x : RV) (hx : ∀ i,0≤x i ∧ x i≤1)
    (d : ℝ) (hd : Best x d) (p : Unrestricted) (hp : HasMarginals p x)
    (w : Fin 41 → ℝ) (hw : ∀ j,0≤w j) (f : Payoff)
    (hf : f=fun S => ∑ j,w j*rayPay j S) (hOne : expect p f = 1)
    (D : ℝ) (hD : D = expect (shift x d) f - 11/16) (hSmall : D < separationNumerator) :
    let η := D/(1-D/separationNumerator)
    lawDistance p uniformSingleton ≤ Real.sqrt (6*η)+((128/5:ℝ)+32/11)*η := by
  dsimp only
  have H := normalized_ray_geometry x hx d hd p hp w hw f hf hOne D hD hSmall
  have ha := absolute_marginal_geometry x (fun i => (hx i).1) _ H.2.2
  have hb := outside_singleton_margin x p hp
  have hc := distance_singleton_le x p hp
  have H₁ := H.1
  have H₂ := H.2.1
  have he := le_abs_self (total x-1)
  linarith only [ha,hb,hc,H₁,H₂,he]


theorem normalized_payoff_total_variation (x : RV) (hx : ∀ i,0≤x i ∧ x i≤1)
    (d : ℝ) (hd : Best x d) (p : Unrestricted) (hp : HasMarginals p x)
    (f : Payoff) (hf : CorrelationGapFinite.Admissible f)
    (hzero : f CorrelationGapFinite.empty=0) (hOne : expect p f=1)
    (D : ℝ) (hD : D=expect (shift x d) f-11/16) (hSmall : D<separationNumerator) :
    let η := D/(1-D/separationNumerator)
    lawDistance p uniformSingleton ≤ Real.sqrt (6*η)+((128/5:ℝ)+32/11)*η := by
  obtain ⟨w,hw,he⟩ := normalized_ray_expansion f hf hzero
  exact normalized_ray_total_variation x hx d hd p hp w hw f he hOne D hD hSmall

#print axioms absolute_marginal_geometry
#print axioms normalized_ray_total_variation
#print axioms normalized_payoff_total_variation
end
end MathProofs.ConcaveCoverage.Box
