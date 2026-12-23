import MathProofs.ThreeWiseSharp.Separation
import MathProofs.ThreeWiseSharp.LowStability

namespace MathProofs.ConcaveCoverage.Box
open scoped BigOperators
open Finset
open CorrelationGapAlmostIndependent
open CorrelationGapFinite (expect HasMarginals hit total)
open MathProofs.ThreeWiseFour.Cone (encodedRayValue)
open MathProofs.ThreeWiseFour.Cone.ExactRayOrbits (rays)
noncomputable section

def separationNumerator : ℝ := 7/432

def otherPay (p : Unrestricted) (w : Fin 41 → ℝ) : ℝ :=
  ∑ j ∈ (univ : Finset (Fin 41)).erase 16,w j*expect p (rayPay j)

theorem normalized_ray_deficit (x : RV) (hx : ∀ i,0≤x i ∧ x i≤1)
    (d : ℝ) (hd : Best x d) (p : Unrestricted) (hp : HasMarginals p x)
    (w : Fin 41 → ℝ) (hw : ∀ j,0≤w j) (f : Payoff)
    (hf : f=fun S => ∑ j,w j*rayPay j S) (hOne : expect p f = 1)
    (D : ℝ) (hD : D = expect (shift x d) f - 11/16) (hSmall : D < separationNumerator) :
    let v := expect p (hit univ)
    let η := D/(1-D/separationNumerator)
    0 < v ∧ otherPay p w ≤ D/separationNumerator ∧
      (expect (shift x d) (hit univ)-(11/16:ℝ)*v)/v ≤ η := by
  dsimp only
  let v := expect p (hit univ)
  let H := expect (shift x d) (hit univ)-(11/16:ℝ)*v
  let g := otherPay p w
  have hv₀ : 0≤v := sum_nonneg (fun S _ =>
    mul_nonneg (hp.nonneg S) (CorrelationGapFinite.hit_nonneg _ _))
  have hH₀ : 0≤H := by
    apply sub_nonneg.mpr
    simpa only [full_ray_eq_hit] using (ray_comparison 16 x hx d hd p hp).1
  have hcomp : g+w 16*v=1 := by
    rw [←hOne,hf]
    unfold g otherPay v
    rw [←full_ray_eq_hit]
    change _ = expect p (fun S => ∑ j,w j*encodedRayValue (rays j) S)
    rw [expect_ray_mix]
    exact sum_erase_add _ _ (mem_univ _)
  have hh := ray_mixture_separation19 x hx d hd p hp w hw f hf
  rw [hOne,mul_one,←hD] at hh
  have hs : (separationNumerator*g)+w 16*H≤D := by
    rw [← sum_erase_add _ _ (show (16:Fin 41)∈(univ : Finset (Fin 41)) from mem_univ _)] at hh
    simp only [if_pos rfl,full_ray_eq_hit] at hh
    apply le_trans _ hh
    apply le_of_eq
    congr 1
    unfold g otherPay separationNumerator
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' : j≠16 := (mem_erase.mp hj).1
    simp only [if_neg hj']
    ring
  have hγ : 0<separationNumerator := by norm_num [separationNumerator]
  have hg : g≤D/separationNumerator := (le_div_iff₀ hγ).mpr (by
    have hn := mul_nonneg (hw 16) hH₀
    nlinarith only [hn,hs])
  have hden : 0 < 1-D/separationNumerator := sub_pos.mpr ((div_lt_one hγ).mpr hSmall)
  have hprod : 1-D/separationNumerator ≤ w 16*v := by linarith only [hg,hcomp]
  have hv : 0<v := pos_of_mul_pos_right (hden.trans_le hprod) (hw 16)
  have ht₁ := mul_le_mul_of_nonneg_left hprod hH₀
  have hg₀ : 0≤g := sum_nonneg (fun j _ => mul_nonneg (hw j)
    (sum_nonneg (fun S _ => mul_nonneg (hp.nonneg S) (rayPay_nonneg j S))))
  have ht₂ := mul_le_mul_of_nonneg_right
    (show w 16*H≤D by nlinarith only [hs,mul_nonneg hγ.le hg₀]) hv₀
  refine ⟨hv,hg,?_⟩
  change H/v≤D/(1-D/separationNumerator)
  rw [div_le_div_iff₀ hv hden]
  nlinarith only [ht₁,ht₂]


theorem normalized_ray_geometry (x : RV) (hx : ∀ i,0≤x i ∧ x i≤1)
    (d : ℝ) (hd : Best x d) (p : Unrestricted) (hp : HasMarginals p x)
    (w : Fin 41 → ℝ) (hw : ∀ j,0≤w j) (f : Payoff)
    (hf : f=fun S => ∑ j,w j*rayPay j S) (hOne : expect p f = 1)
    (D : ℝ) (hD : D = expect (shift x d) f - 11/16) (hSmall : D < separationNumerator) :
    let s := total x
    let v := expect p (hit univ)
    let η := D/(1-D/separationNumerator)
    |s-1| ≤ (64/5:ℝ)*η ∧ min s 1-v ≤ (16/11:ℝ)*η ∧
      (if s≤1 then ∑ i,(x i-s/4)^2 else ∑ i,(x i/s-1/4)^2) ≤ 6*η := by
  dsimp only
  let s := total x
  let v := expect p (hit univ)
  let η := D/(1-D/separationNumerator)
  let H := expect (shift x d) (hit univ)-(11/16:ℝ)*v
  obtain ⟨hv,_,h⟩ := normalized_ray_deficit x hx d hd p hp w hw f hf hOne D hD hSmall
  change H/v≤η at h
  have hvcap : v≤ min s 1 := hit_upper_min hp univ
  have hv₁ : v≤1 := hvcap.trans (min_le_right _ _)
  have hH₀ : 0≤H := by
    apply sub_nonneg.mpr
    simpa only [full_ray_eq_hit] using (ray_comparison 16 x hx d hd p hp).1
  have hη : 0≤η := (div_nonneg hH₀ hv.le).trans h
  have hH : H≤η*v := (div_le_iff₀ hv).mp h
  have hHη : H≤η := hH.trans (by simpa using mul_le_mul_of_nonneg_left hv₁ hη)
  have hgap : (11/16:ℝ)*(min s 1-v)≤H := by
    have hB : (11/16:ℝ)*min s 1≤expect (shift x d) (hit univ) :=
      best_hit hx hd univ
    dsimp [H]
    linarith only [hB]
  refine ⟨?_,by linarith only [hgap,hHη],?_⟩
  · by_cases hs : s≤1
    · rw [abs_of_nonpos (sub_nonpos.mpr hs)]
      have hs₀ : 0<s := hv.trans_le (hvcap.trans (min_le_left _ _))
      have hpoly : s*(1-s)/4≤s*(1-s)*(5-s)/16 := by
        nlinarith only [mul_nonneg hs₀.le (sq_nonneg (1-s))]
      have hfull := best_full_low_stability hx hd hs p hp
      change s*(1-s)*(5-s)/16+(∑ i,(x i-s/4)^2)/6+(11/16:ℝ)*(s-v)≤H at hfull
      have hvar : 0≤∑ i,(x i-s/4)^2 := sum_nonneg (fun i _ => sq_nonneg _)
      have hvₛ : v≤s := hvcap.trans (min_le_left _ _)
      have h' : s*((1-s)/4)≤η*s := by
        have H₁ := mul_le_mul_of_nonneg_left hvₛ hη
        nlinarith only [hfull,hpoly,hvar,hvₛ,hH,H₁]
      have h'' : (1-s)/4≤η := le_of_mul_le_mul_left (by simpa [mul_comm] using h') hs₀
      linarith only [h'',hη]
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hs))]
      have hfull := (best_full_high_stability hx hd (lt_of_not_ge hs)).1
      dsimp [H] at hHη
      linarith only [hfull,hHη,hv₁]
  · by_cases hs : s≤1
    · rw [if_pos hs]
      have hs₀ : 0≤s := hv.le.trans (hvcap.trans (min_le_left _ _))
      have hpoly : 0≤s*(1-s)*(5-s)/16 :=
        div_nonneg (mul_nonneg (mul_nonneg hs₀ (by linarith)) (by linarith)) (by norm_num)
      have hvₛ : v≤s := hvcap.trans (min_le_left _ _)
      have hfull := best_full_low_stability hx hd hs p hp
      change s*(1-s)*(5-s)/16+(∑ i,(x i-s/4)^2)/6+(11/16:ℝ)*(s-v)≤H at hfull
      linarith only [hfull,hHη,hpoly,hvₛ]
    · rw [if_neg hs]
      have hfull := (best_full_high_stability hx hd (lt_of_not_ge hs)).2
      dsimp [H] at hHη
      linarith only [hfull,hHη,hv₁]

#print axioms normalized_ray_deficit
#print axioms normalized_ray_geometry
end
end MathProofs.ConcaveCoverage.Box
