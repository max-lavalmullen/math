import MathProofs.ThreeWiseSharp.OptimalLeadingTV
import MathProofs.ThreeWiseSharp.CubicConeTV

namespace MathProofs.ConcaveCoverage.Box
open scoped BigOperators
open Finset
open CorrelationGapAlmostIndependent
open CorrelationGapFinite (expect HasMarginals hit total pointMix)
noncomputable section

theorem low_full_hit_L1 {x : RV} {d : ℝ} (hx : ∀ i,0≤x i ∧ x i≤1)
    (hd : Best x d) (hs : total x≤1) :
    ((∑ i,|x i-total x/4|)/2)^2/4+total x*(1-total x)*(5-total x)/16 ≤
      expect (shift x d) (hit univ)-(11/16:ℝ)*total x := by
  rw [best_full_low_score hx hd hs]
  let s := total x
  let m := s/4
  have hm : m≤1/4 := by dsimp [m,s]; linarith
  have hsum0 : (x 0-m)+(x 1-m)+(x 2-m)+(x 3-m)=0 := by
    dsimp [m,s]; rw [total,Fin.sum_univ_four]; ring
  have hy (i : I) : -m≤x i-m := by linarith only [(hx i).1]
  have H := ThreeWiseStability.cubic_balanced_L1 m hm (fun i=>x i-m) hy (by
    rw [Fin.sum_univ_four]; exact hsum0)
  have h := ThreeWiseStability.centeredIdentity m (x 0-m) (x 1-m) (x 2-m) (x 3-m) hsum0
  rw [show m+(x 0-m)=x 0 by ring,show m+(x 1-m)=x 1 by ring,
    show m+(x 2-m)=x 2 by ring,show m+(x 3-m)=x 3 by ring] at h
  have h0 : ThreeWiseStability.low m m m m-(11/16:ℝ)*s=s*(1-s)*(5-s)/16 := by
    dsimp [m,ThreeWiseStability.low]; ring
  change ((∑ i,|x i-m|)/2)^2/4+s*(1-s)*(5-s)/16 ≤ _-(11/16:ℝ)*s
  simp only [Fin.sum_univ_four,ThreeWiseStability.centeredLoss] at H
  simp only [Fin.sum_univ_four,ParityBalance.gapScore,Fin.prod_univ_four]
  unfold ThreeWiseStability.low at h h0
  nlinarith only [H,h,h0]

theorem total_one_sharp_L1 {x : RV} {d : ℝ} (hx : ∀ i,0≤x i ∧ x i≤1)
    (hd : Best x d) (hs : total x=1) :
    (lawDistance (pointMix x) uniformSingleton)^2/4 ≤
      expect (shift x d) (hit univ)-11/16 := by
  have H := low_full_hit_L1 hx hd hs.le
  unfold uniformSingleton
  rw [pointMix_distance]
  simpa [hs] using H

theorem half_L1_triangle (x y : RV) :
    (∑ i,|x i-1/4|)/2 ≤ (∑ i,|x i-y i|)/2+(∑ i,|y i-1/4|)/2 := by
  have h : (∑ i,|x i-1/4|) ≤ ∑ i,(|x i-y i|+|y i-1/4|) := by
    apply sum_le_sum
    intro i _
    rw [show x i-1/4=(x i-y i)+(y i-1/4) by ring]
    exact abs_add_le _ _
  rw [sum_add_distrib] at h
  linarith only [h]

theorem normalized_ray_exact_sqrt_bound (x : RV) (hx : ∀ i,0≤x i ∧ x i≤1)
    (d : ℝ) (hd : Best x d) (p : Unrestricted) (hp : HasMarginals p x)
    (w : Fin 41 → ℝ) (hw : ∀ j,0≤w j) (f : Payoff)
    (hf : f=fun S => ∑ j,w j*rayPay j S) (hOne : expect p f=1)
    (D : ℝ) (hD : D=expect (shift x d) f-11/16) (hSmall : D<separationNumerator) :
    let η := D/(1-D/separationNumerator)
    lawDistance p uniformSingleton≤2*Real.sqrt η+((128/5:ℝ)+32/11)*η := by
  dsimp only
  let η := D/(1-D/separationNumerator)
  let v := expect p (hit univ)
  let H := expect (shift x d) (hit univ)-(11/16:ℝ)*v
  let s := total x
  obtain ⟨hv,_,hdiff⟩ := normalized_ray_deficit x hx d hd p hp w hw f hf hOne D hD hSmall
  have hvcap : v≤ min s 1 := hit_upper_min hp univ
  have hv₁ : v≤1 := hvcap.trans (min_le_right _ _)
  have hH₀ : 0≤H := by
    apply sub_nonneg.mpr
    simpa only [full_ray_eq_hit] using (ray_comparison 16 x hx d hd p hp).1
  have hη : 0≤η := (div_nonneg hH₀ hv.le).trans hdiff
  have hH : H≤η := ((div_le_iff₀ hv).mp hdiff).trans
    (by simpa using mul_le_mul_of_nonneg_left hv₁ hη)
  have hroot {L : ℝ} (hL : 0≤L) (h : L^2/4≤η) : L≤2*Real.sqrt η := by
    by_contra! hp
    have ht : 0 < L-2*Real.sqrt η := sub_pos.mpr hp
    have hh : 0 < L+2*Real.sqrt η := by
      linarith only [hp,hL,Real.sqrt_nonneg η]
    nlinarith only [h,Real.sq_sqrt hη,mul_pos ht hh]
  have ha : (∑ i,|x i-1/4|)/2 ≤ |s-1|/2+2*Real.sqrt η := by
    by_cases hs : s≤1
    · let y : RV := fun i=>x i-s/4+1/4
      have he (i : I) : x i-y i=(s-1)/4 := by unfold y; ring
      have he' (i : I) : y i-1/4=x i-s/4 := by unfold y; ring
      have h1 : (∑ i,|x i-y i|)=|s-1| := by
        simp [he,abs_div]; ring
      have h2 := half_L1_triangle x y
      simp only [h1,he'] at h2
      have hh := low_full_hit_L1 hx hd hs
      have hpoly : 0≤s*(1-s)*(5-s)/16 :=
        div_nonneg (mul_nonneg (mul_nonneg (hv.le.trans (hvcap.trans (min_le_left _ _))) (by linarith))
          (by linarith)) (by norm_num)
      have hvS : v≤s := hvcap.trans (min_le_left _ _)
      have hb : ((∑ i,|x i-s/4|)/2)^2/4≤η := by
        change _+s*(1-s)*(5-s)/16≤expect (shift x d) (hit univ)-(11/16:ℝ)*s at hh
        dsimp [H] at hH
        linarith only [hh,hpoly,hvS,hH]
      exact h2.trans (add_le_add_left (hroot (by positivity) hb) _)
    · let z : RV := fun i=>x i/s
      have hsp : 1<s := lt_of_not_ge hs
      have hZ (i : I) : 0≤z i ∧ z i≤1 :=
        ⟨div_nonneg (hx i).1 (by linarith), (div_le_self (hx i).1 hsp.le).trans (hx i).2⟩
      have hz1 : total z=1 := by
        show (∑ i,x i/s)=1
        rw [←Finset.sum_div]
        change s/s=1
        exact div_self (by linarith)
      have h1 : (∑ i,|x i-z i|)=|s-1| := by
        have he (i : I) : 0≤x i-z i := sub_nonneg.mpr (div_le_self (hx i).1 hsp.le)
        simp_rw [abs_of_nonneg (he _),sum_sub_distrib,show (∑ i,z i)=1 from hz1,
          abs_of_nonneg (sub_nonneg.mpr hsp.le)]
        rfl
      have h2 := half_L1_triangle x z
      rw [h1] at h2
      obtain ⟨T,q,hT,hm,rfl,hind,_⟩ := attaining_shift z hZ (by decide)
      let c := CorrelationGapFinite.productLaw z T
      have hc : Best z c := ⟨T,hT,rfl,hm⟩
      have hq : IsAlmostIndependent z (shift z c) := hind
      have hl := low_full_hit_L1 hZ hc hz1.le
      rw [hz1] at hl
      simp only [sub_self,zero_mul,mul_zero,zero_div,add_zero,mul_one] at hl
      have ht := augmented_full_score_ge_scaled x hx d hd hsp _ hq
      have hb : ((∑ i,|z i-1/4|)/2)^2/4≤η := by
        dsimp [H] at hH
        linarith only [hl,ht,hH,hv₁]
      exact h2.trans (add_le_add_left (hroot (by positivity) hb) _)
  have hb := outside_singleton_margin x p hp
  have hc := distance_singleton_le x p hp
  have he := le_abs_self (s-1)
  have geo := normalized_ray_geometry x hx d hd p hp w hw f hf hOne D hD hSmall
  have ht := geo.1
  have he' := geo.2.1
  change lawDistance p uniformSingleton≤2*Real.sqrt η+((128/5:ℝ)+32/11)*η
  linarith only [ha,hb,hc,ht,he',he]

#print axioms low_full_hit_L1
#print axioms total_one_sharp_L1
#print axioms normalized_ray_exact_sqrt_bound
end
end MathProofs.ConcaveCoverage.Box
