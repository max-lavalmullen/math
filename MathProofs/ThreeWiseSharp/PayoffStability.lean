import MathProofs.ThreeWiseSharp.TV

namespace MathProofs.ConcaveCoverage.Box
open scoped BigOperators
open Finset
open CorrelationGapAlmostIndependent
open CorrelationGapFinite (expect HasMarginals hit total single Admissible empty)
open MathProofs.ThreeWiseFour.Cone (encodedRayValue)
open MathProofs.ThreeWiseFour.Cone.ExactRayOrbits (rays)
open MathProofs.ThreeWiseFour.Bits (encBundle)
noncomputable section

def residual (w : Fin 41 → ℝ) : Payoff :=
  fun S => ∑ j ∈ (univ : Finset (Fin 41)).erase 16,w j*rayPay j S

theorem residual_nonneg (w : Fin 41 → ℝ) (hw : ∀ j,0≤w j) (S : Bundle I) :
    0≤residual w S := sum_nonneg (fun j _ => mul_nonneg (hw j) (rayPay_nonneg j S))

theorem ray_all_singleton_control_data :
    ∀ (j : Fin 41) (S : Bundle I), rays j (encBundle S) ≤
      ∑ i : I, rays j (encBundle (single i)) := by decide +kernel

theorem ray_all_singleton_control (j : Fin 41) (S : Bundle I) :
    rayPay j S ≤ ∑ i : I,rayPay j (single i) := by
  unfold rayPay encodedRayValue
  exact_mod_cast ray_all_singleton_control_data j S

theorem residual_singleton_control (w : Fin 41 → ℝ) (hw : ∀ j,0≤w j) (S : Bundle I) :
    residual w S ≤ ∑ i,residual w (single i) := by
  unfold residual
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (ray_all_singleton_control j S) (hw j)

theorem expect_residual (p : Unrestricted) (w : Fin 41 → ℝ) :
    expect p (residual w)=otherPay p w := by
  simp only [residual,otherPay,CorrelationGapFinite.expect,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro S _
  ring

theorem payoff_other_split (w : Fin 41 → ℝ) (f : Payoff)
    (hf : f=fun S => ∑ j,w j*rayPay j S) :
    f=fun S=>residual w S+w 16*hit univ S := by
  rw [hf]
  funext S
  unfold residual
  rw [←full_ray_eq_hit]
  exact (sum_erase_add _ _ (mem_univ _)).symm

theorem point_difference_le_doubleTV (p q : Unrestricted) (S : Bundle I) :
    |p S-q S|≤2*lawDistance p q := by
  have h := single_le_sum (f:=fun T : Bundle I => |p T-q T|)
    (fun T _=>abs_nonneg _) (mem_univ S)
  unfold lawDistance
  linarith only [h]

theorem residual_pointwise_budget (p : Unrestricted) (w : Fin 41 → ℝ)
    (hp : ∀ S,0≤p S) (hw : ∀ j,0≤w j) (hs : ∀ i,p (single i)≥1/8) (S : Bundle I) :
    residual w S≤8*otherPay p w := by
  have hm : (∑ i : I,p (single i)*residual w (single i))≤expect p (residual w) := by
    have him : (∑ T ∈ singletonSet,p T*residual w T)=
        ∑ i : I,p (single i)*residual w (single i) := sum_image single_injective.injOn
    rw [←him]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ singletonSet)
      (fun T _ _ => mul_nonneg (hp T) (residual_nonneg w hw T))
  have ht : (∑ i : I,residual w (single i))/8≤∑ i : I,p (single i)*residual w (single i) := by
    rw [sum_div]
    apply sum_le_sum
    intro i _
    have H := mul_le_mul_of_nonneg_right (hs i) (residual_nonneg w hw (single i))
    linarith only [H]
  rw [expect_residual] at hm
  have h := residual_singleton_control w hw S
  linarith only [ht,hm,h]

theorem normalized_payoff_uniform_stability (x : RV) (hx : ∀ i,0≤x i ∧ x i≤1)
    (d : ℝ) (hd : Best x d) (p : Unrestricted) (hp : HasMarginals p x)
    (f : Payoff) (hf : Admissible f) (hz : f empty=0) (hOne : expect p f=1)
    (D : ℝ) (hD : D=expect (shift x d) f-11/16) (hSmall : D<separationNumerator)
    (hclose : let η := D/(1-D/separationNumerator)
      Real.sqrt (6*η)+((128/5:ℝ)+32/11)*η ≤ 1/16) :
    let η := D/(1-D/separationNumerator)
    ∀ S, |f S-hit univ S|≤600*η := by
  dsimp only
  let η := D/(1-D/separationNumerator)
  let v := expect p (hit univ)
  obtain ⟨w,hw,hf'⟩ := normalized_ray_expansion f hf hz
  have ⟨hv,hg,_⟩ := normalized_ray_deficit x hx d hd p hp w hw f hf' hOne D hD hSmall
  have ⟨htotal,hvdef,_⟩ := normalized_ray_geometry x hx d hd p hp w hw f hf' hOne D hD hSmall
  have htv := (normalized_ray_total_variation x hx d hd p hp w hw f hf' hOne D hD hSmall).trans hclose
  have hsing (i : I) : p (single i)≥1/8 := by
    have h := point_difference_le_doubleTV p uniformSingleton (single i)
    have he : uniformSingleton (single i)=(1/4:ℝ) := by
      rw [uniformSingleton_value,if_pos ((in_singletonSet _).mpr ⟨i,rfl⟩)]
    rw [he] at h
    have hh := neg_abs_le (p (single i)-1/4)
    linarith only [h,hh,htv]
  have hvL : (7/8:ℝ)≤v := by
    have h := point_difference_le_doubleTV p uniformSingleton noneOn
    have he : uniformSingleton noneOn=0 := by
      rw [uniformSingleton_value,if_neg (by decide +kernel)]
    rw [he,sub_zero,abs_of_nonneg (hp.nonneg _)] at h
    dsimp [v]
    rw [expect_full_hit _ hp.mass]
    linarith only [h,htv]
  have hgv : 0≤otherPay p w := by
    rw [←expect_residual]
    exact sum_nonneg (fun S _ => mul_nonneg (hp.nonneg S) (residual_nonneg w hw S))
  have hγ : 0<separationNumerator := by norm_num [separationNumerator]
  have hD₀ : 0≤D := by
    by_contra! H
    have hn := div_neg_of_neg_of_pos H hγ
    linarith only [hgv,hg,hn]
  have hηD : D≤η := by
    have hpD := (div_lt_one hγ).mpr hSmall
    have hN := div_nonneg hD₀ hγ.le
    exact (le_div_iff₀ (sub_pos.mpr hpD)).mpr (by nlinarith only [mul_nonneg hD₀ hN])
  have hgb : otherPay p w≤η/separationNumerator :=
    hg.trans (div_le_div_of_nonneg_right hηD hγ.le)
  have hcomp : w 16*v+otherPay p w=1 := by
    have he := payoff_other_split w f hf'
    rw [he] at hOne
    unfold CorrelationGapFinite.expect at hOne
    simp only [mul_add,sum_add_distrib] at hOne
    have hb := expect_residual p w
    unfold CorrelationGapFinite.expect at hb
    rw [hb] at hOne
    simp only [mul_left_comm (p _) (w 16),←mul_sum] at hOne
    change otherPay p w+w 16*v=1 at hOne
    linarith only [hOne]
  have hv₁ : v≤1 := by
    dsimp [v]; rw [expect_full_hit _ hp.mass]
    linarith only [hp.nonneg noneOn]
  have hvDev : 1-v≤((64/5:ℝ)+16/11)*η := by
    have h1 : 1 ≤ min (total x) 1+|total x-1| := by
      by_cases h : total x≤1
      · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
        linarith
      · rw [min_eq_right (le_of_not_ge h)]
        linarith [abs_nonneg (total x-1)]
    change min (total x) 1-v≤(16/11:ℝ)*η at hvdef
    linarith only [htotal,hvdef,h1]
  have hAbs : |w 16-1| ≤ (8/7:ℝ)*(1-v+otherPay p w) := by
    have he : (w 16-1)*v=1-v-otherPay p w := by nlinarith only [hcomp]
    have ht : |w 16-1| * v ≤ 1-v+otherPay p w := by
      calc
        _ = |(w 16-1)*v| := by rw [abs_mul,abs_of_nonneg hv.le]
        _ = |(1-v)+(-otherPay p w)| := by rw [he]; congr 1
        _ ≤ _ := by
          have H:=abs_add_le (1-v) (-otherPay p w)
          rwa [abs_neg,abs_of_nonneg (sub_nonneg.mpr hv₁),abs_of_nonneg hgv] at H
    nlinarith only [ht,mul_le_mul_of_nonneg_left hvL (abs_nonneg (w 16-1))]
  intro S
  have he : f S-hit univ S=residual w S+(w 16-1)*hit univ S := by
    rw [payoff_other_split w f hf']
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (residual_nonneg w hw S),
    abs_of_nonneg (CorrelationGapFinite.hit_nonneg _ _)]
  have hh : hit univ S≤1 := by unfold hit; split <;> norm_num
  have ht := mul_le_mul_of_nonneg_left hh (abs_nonneg (w 16-1))
  have hbud := residual_pointwise_budget p w hp.nonneg hw hsing S
  change _ ≤ 600*η
  norm_num [separationNumerator] at hgb
  linarith only [hAbs,hbud,ht,hgb,hvDev,show 0≤η from hD₀.trans hηD]

#print axioms normalized_payoff_uniform_stability
end
end MathProofs.ConcaveCoverage.Box
