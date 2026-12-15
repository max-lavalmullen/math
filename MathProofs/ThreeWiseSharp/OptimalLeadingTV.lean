import Mathlib.Tactic.FunProp
import MathProofs.ThreeWiseSharp.OptimalTV
import MathProofs.ThreeWiseSharp.TV

namespace ThreeWiseStability

theorem centeredSharper (m a b c d R : ℝ) (hs : a+b+c+d=0)
    (hm : m ≤ 1/4) (ha : -R≤a) (hb : -R≤b) (hc : -R≤c) (hd : -R≤d) :
    (1/4-R/3)*(a^2+b^2+c^2+d^2)≤
      low (m+a) (m+b) (m+c) (m+d)-low m m m m := by
  rw [centeredIdentity m a b c d hs]
  have hsum := add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (show 0≤a+R by linarith) (sq_nonneg a))
    (mul_nonneg (show 0≤b+R by linarith) (sq_nonneg b)))
    (mul_nonneg (show 0≤c+R by linarith) (sq_nonneg c)))
    (mul_nonneg (show 0≤d+R by linarith) (sq_nonneg d))
  have hmargin := mul_nonneg (show 0≤1/4-m by linarith)
    (show 0≤a^2+b^2+c^2+d^2 by positivity)
  nlinarith only [hsum,hmargin]

end ThreeWiseStability

namespace MathProofs.ConcaveCoverage.Box
open scoped BigOperators
open Finset
open CorrelationGapAlmostIndependent
open CorrelationGapFinite (expect HasMarginals hit total single pointMix)
noncomputable section

def quarterPair (t : ℝ) : RV := ![1/4+t,1/4+t,1/4-t,1/4-t]

theorem quarterPair_box (t : ℝ) (ht₀ : -1/4≤t) (ht₁ : t≤1/4) :
    ∀ i,0≤quarterPair t i ∧ quarterPair t i≤1 := by
  intro i
  fin_cases i <;> simp [quarterPair] <;> (try constructor) <;> norm_num <;> linarith

theorem quarterPair_total (t : ℝ) : total (quarterPair t)=1 := by
  simp [total,Fin.sum_univ_four,quarterPair] <;> linarith

theorem quarterPair_comparator (t : ℝ) (ht₀ : -1/4≤t) (ht₁ : t≤1/4) :
    HasMarginals (pointMix (quarterPair t)) (quarterPair t) := by
  refine ⟨?_,?_,?_⟩
  · intro S
    exact sum_nonneg (fun i _ => mul_nonneg (quarterPair_box t ht₀ ht₁ i).1
      (CorrelationGapFinite.dirac_nonneg _ _))
  · rw [←CorrelationGapFinite.expect_const_one,CorrelationGapFinite.expect_pointMix]
    simpa [total] using quarterPair_total t
  · exact CorrelationGapFinite.pointMix_marginal (quarterPair t)

theorem quarterPair_exact (t : ℝ) (ht₀ : -1/4≤t) (ht₁ : t≤1/4)
    (d : ℝ) (hd : Best (quarterPair t) d) :
    expect (shift (quarterPair t) d) (hit univ)-(11/16:ℝ)*
      expect (pointMix (quarterPair t)) (hit univ)=t^2 ∧
      lawDistance (pointMix (quarterPair t)) uniformSingleton=2*|t| := by
  constructor
  · have hc : expect (pointMix (quarterPair t)) (hit univ)=1 := by
      rw [CorrelationGapFinite.pointMix_hit]
      simpa [total] using quarterPair_total t
    rw [hc,mul_one,best_full_low_score (quarterPair_box t ht₀ ht₁) hd (quarterPair_total t).le]
    simp [ParityBalance.gapScore,Fin.prod_univ_four,quarterPair]
    ring
  · unfold uniformSingleton
    rw [pointMix_distance,Fin.sum_univ_four]
    change (|(1/4:ℝ)+t-1/4|+|(1/4:ℝ)+t-1/4|+|(1/4:ℝ)-t-1/4|+|(1/4:ℝ)-t-1/4|)/2=2*|t|
    rw [show (1/4:ℝ)+t-1/4=t by ring,show (1/4:ℝ)-t-1/4=-t by ring,abs_neg]
    ring


theorem sharper_low_score {x : RV} {d : ℝ} (hx : ∀ i,0≤x i ∧ x i≤1)
    (hd : Best x d) (hs : total x≤1) (R : ℝ) (hR : ∀ i,-R≤x i-total x/4) :
    (1/4-R/3)*(∑ i,(x i-total x/4)^2) +
      total x*(1-total x)*(5-total x)/16 ≤ expect (shift x d) (hit univ)-(11/16:ℝ)*total x := by
  rw [best_full_low_score hx hd hs]
  let s:=total x
  let m:=s/4
  have hsum0 : (x 0-m)+(x 1-m)+(x 2-m)+(x 3-m)=0 := by
    dsimp [m,s]
    rw [total,Fin.sum_univ_four]
    ring
  have hm : m ≤ 1/4 := by dsimp [m,s]; linarith
  have H := ThreeWiseStability.centeredSharper m (x 0-m) (x 1-m) (x 2-m) (x 3-m) R hsum0 hm
    (hR 0) (hR 1) (hR 2) (hR 3)
  rw [show m+(x 0-m)=x 0 by ring,show m+(x 1-m)=x 1 by ring,
    show m+(x 2-m)=x 2 by ring,show m+(x 3-m)=x 3 by ring] at H
  have H' : ThreeWiseStability.low m m m m-(11/16:ℝ)*s=s*(1-s)*(5-s)/16 := by
    dsimp [m,ThreeWiseStability.low]; ring
  simp only [Fin.sum_univ_four,ParityBalance.gapScore,Fin.prod_univ_four,ThreeWiseStability.low]
  change (1/4-R/3)*((x 0-m)^2+(x 1-m)^2+(x 2-m)^2+(x 3-m)^2)+
    s*(1-s)*(5-s)/16≤_-(11/16:ℝ)*s
  unfold ThreeWiseStability.low at H H'
  linarith only [H,H']

theorem augmented_full_score_ge_scaled (x : RV) (hx : ∀ i,0≤x i ∧ x i≤1)
    (d : ℝ) (hd : Best x d) (hs : 1<total x)
    (q : Law I) (hq : IsAlmostIndependent (fun i=>x i/total x) q) :
    expect q (hit univ)≤expect (shift x d) (hit univ) := by
  let y : RV := fun i=>x i/total x
  have hxy (i : I) : y i ≤ x i ∧ x i ≤ 1 :=
    ⟨div_le_self (hx i).1 hs.le,(hx i).2⟩
  have hy (i : I) : 0≤y i ∧ y i≤1 :=
    ⟨div_nonneg (hx i).1 (by linarith), (hxy i).1.trans (hx i).2⟩
  obtain ⟨p,hp,hpn,_⟩ := raise_marginals q y x hq (by decide) hy hxy
  have he : expect q (hit univ)≤expect p (hit univ) := by
    rw [expect_full_hit _ hq.1.mass,expect_full_hit _ hp.1.mass,hpn]
    apply sub_le_sub_left
    exact mul_le_of_le_one_left (hq.1.nonneg _) (prod_le_one
      (fun i _=>(failureScale_spec y x hy hxy i).1)
      (fun i _=>(failureScale_spec y x hy hxy i).2.1))
  exact he.trans (best_maximizes_full_hit x hx d hd p hp)

theorem absolute_coordinate_le_root (u : RV) (i : I) (E : ℝ) (hu : (∑ j,(u j)^2)≤E) :
    |u i|≤Real.sqrt E := by
  rw [←Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact (single_le_sum (f:=fun j : I=>(u j)^2) (fun j _=>sq_nonneg _) (mem_univ i)).trans hu


theorem normalized_ray_leading_bound (x : RV) (hx : ∀ i,0≤x i ∧ x i≤1)
    (d : ℝ) (hd : Best x d) (p : Unrestricted) (hp : HasMarginals p x)
    (w : Fin 41 → ℝ) (hw : ∀ j,0≤w j) (f : Payoff)
    (hf : f=fun S => ∑ j,w j*rayPay j S) (hOne : expect p f=1)
    (D : ℝ) (hD : D=expect (shift x d) f-11/16) (hSmall : D<separationNumerator)
    (hRadius : let η := D/(1-D/separationNumerator); Real.sqrt (6*η) < 3/4) :
    let η := D/(1-D/separationNumerator)
    let κ := 1/4-Real.sqrt (6*η)/3
    lawDistance p uniformSingleton≤Real.sqrt (η/κ)+((128/5:ℝ)+32/11)*η := by
  dsimp only at hRadius ⊢
  let η := D/(1-D/separationNumerator)
  let R := Real.sqrt (6*η)
  let κ := 1/4-R/3
  let v := expect p (hit univ)
  let H := expect (shift x d) (hit univ)-(11/16:ℝ)*v
  let s := total x
  have hκ : 0<κ := by dsimp [κ,R,η]; linarith only [hRadius]
  obtain ⟨hv,_,hdiff⟩ := normalized_ray_deficit x hx d hd p hp w hw f hf hOne D hD hSmall
  have hvcap : v≤ min s 1 := hit_upper_min hp univ
  have hv₁ : v≤1 := hvcap.trans (min_le_right _ _)
  have hH₀ : 0≤H := by
    apply sub_nonneg.mpr
    simpa only [full_ray_eq_hit] using (ray_comparison 16 x hx d hd p hp).1
  have hη : 0≤η := (div_nonneg hH₀ hv.le).trans hdiff
  have hH : H≤η := ((div_le_iff₀ hv).mp hdiff).trans
    (by simpa using mul_le_mul_of_nonneg_left hv₁ hη)
  have geo := normalized_ray_geometry x hx d hd p hp w hw f hf hOne D hD hSmall
  have hvar : (if s≤1 then ∑ i,(x i-s/4)^2 else ∑ i,(x i/s-1/4)^2)≤η/κ := by
    by_cases hs : s≤1
    · rw [if_pos hs]
      have hg := geo.2.2
      rw [if_pos hs] at hg
      have hz (i : I) : -R≤x i-s/4 := by
        exact (neg_le_neg (absolute_coordinate_le_root (fun j=>x j-s/4) i (6*η) hg)).trans
          (neg_abs_le _)
      have hl := sharper_low_score hx hd hs R hz
      have hpoly : 0≤s*(1-s)*(5-s)/16 :=
        div_nonneg (mul_nonneg (mul_nonneg (hv.le.trans (hvcap.trans (min_le_left _ _))) (by linarith))
          (by linarith)) (by norm_num)
      have hvS : v≤s := hvcap.trans (min_le_left _ _)
      apply (le_div_iff₀ hκ).mpr
      change (1/4-R/3)*(∑ i,(x i-s/4)^2)+s*(1-s)*(5-s)/16≤
        expect (shift x d) (hit univ)-(11/16:ℝ)*s at hl
      change _ * (1/4-R/3)≤η
      dsimp [H] at hH
      linarith only [hl,hpoly,hvS,hH]
    · rw [if_neg hs]
      let z : RV := fun i=>x i/s
      have hsp : 1<s := lt_of_not_ge hs
      have hZ (i : I) : 0≤z i ∧ z i≤1 :=
        ⟨div_nonneg (hx i).1 (by linarith), (div_le_self (hx i).1 hsp.le).trans (hx i).2⟩
      have hz1 : total z=1 := by
        show (∑ i,x i/s)=1
        rw [←Finset.sum_div]
        change s/s=1
        exact div_self (by linarith)
      obtain ⟨T,q,hT,hm,rfl,hind,_⟩ := attaining_shift z hZ (by decide)
      let c := CorrelationGapFinite.productLaw z T
      have hc : Best z c := ⟨T,hT,rfl,hm⟩
      have hq : IsAlmostIndependent z (shift z c) := hind
      have hg := geo.2.2
      rw [if_neg hs] at hg
      have hzR (i : I) : -R≤z i-total z/4 := by
        rw [hz1]
        exact (neg_le_neg (absolute_coordinate_le_root (fun j=>z j-1/4) i (6*η) hg)).trans
          (neg_abs_le _)
      have hl := sharper_low_score hZ hc hz1.le R hzR
      rw [hz1] at hl
      simp only [sub_self,zero_mul,mul_zero,zero_div,add_zero,mul_one] at hl
      have ht := augmented_full_score_ge_scaled x hx d hd hsp _ hq
      apply (le_div_iff₀ hκ).mpr
      change (∑ i,(z i-1/4)^2)*(1/4-R/3)≤η
      dsimp [H] at hH
      linarith only [hl,ht,hH,hv₁]
  have ha := absolute_marginal_geometry x (fun i => (hx i).1) _ hvar
  have hb := outside_singleton_margin x p hp
  have hc := distance_singleton_le x p hp
  have he := le_abs_self (s-1)
  have ht := geo.1
  have hd' := geo.2.1
  change lawDistance p uniformSingleton≤Real.sqrt (η/κ)+((128/5:ℝ)+32/11)*η
  linarith only [ha,hb,hc,ht,hd',he]


def leadMass (D : ℝ) : ℝ := 1-D/separationNumerator
def leadEta (D : ℝ) : ℝ := D/leadMass D
def leadCurvature (D : ℝ) : ℝ := 1/4-Real.sqrt (6*leadEta D)/3

def leadEnvelope (D : ℝ) : ℝ :=
  Real.sqrt (1/(leadMass D*leadCurvature D))+
    ((128/5:ℝ)+32/11)*(Real.sqrt D/leadMass D)

theorem leadEnvelope_zero : leadEnvelope 0=2 := by
  norm_num [leadEnvelope,leadMass,leadCurvature,leadEta,separationNumerator]

theorem leadEnvelope_continuous :
    Filter.Tendsto leadEnvelope (nhds 0) (nhds 2) := by
  have h : ContinuousAt leadEnvelope 0 := by
    unfold leadEnvelope leadCurvature leadEta leadMass
    fun_prop (disch := norm_num [separationNumerator])
  simpa [ContinuousAt,leadEnvelope_zero] using h

theorem leadEnvelope_factor (D : ℝ) (h₀ : 0<D) (hs : D<separationNumerator)
    (hR : Real.sqrt (6*leadEta D)<3/4) :
    Real.sqrt (leadEta D/leadCurvature D)+((128/5:ℝ)+32/11)*leadEta D =
      Real.sqrt D*leadEnvelope D := by
  have hγ : 0<separationNumerator := by norm_num [separationNumerator]
  have hm : 0<leadMass D := sub_pos.mpr ((div_lt_one hγ).mpr hs)
  have hk : 0<leadCurvature D := by unfold leadCurvature; linarith only [hR]
  have a : leadEta D/leadCurvature D=D*(1/(leadMass D*leadCurvature D)) := by
    unfold leadEta
    field_simp [hm.ne',hk.ne']
  have b : leadEta D=Real.sqrt D*(Real.sqrt D/leadMass D) := by
    unfold leadEta
    field_simp [hm.ne']
  unfold leadEnvelope
  rw [a,Real.sqrt_mul h₀.le,b]
  ring

theorem normalized_payoff_leading_bound (x : RV) (hx : ∀ i,0≤x i ∧ x i≤1)
    (d : ℝ) (hd : Best x d) (p : Unrestricted) (hp : HasMarginals p x)
    (f : Payoff) (hf : CorrelationGapFinite.Admissible f)
    (hz : f CorrelationGapFinite.empty=0) (hOne : expect p f=1)
    (D : ℝ) (hD : D=expect (shift x d) f-11/16) (h₀ : 0<D) (hSmall : D<separationNumerator)
    (hR : Real.sqrt (6*leadEta D)<3/4) :
    lawDistance p uniformSingleton≤Real.sqrt D*leadEnvelope D := by
  obtain ⟨w,hw,he⟩ := normalized_ray_expansion f hf hz
  have H := normalized_ray_leading_bound x hx d hd p hp w hw f he hOne D hD hSmall hR
  exact H.trans_eq (leadEnvelope_factor D h₀ hSmall hR)

#print axioms ThreeWiseStability.centeredSharper
#print axioms quarterPair_exact
#print axioms sharper_low_score
#print axioms augmented_full_score_ge_scaled
#print axioms leadEnvelope_continuous
#print axioms normalized_payoff_leading_bound
end
end MathProofs.ConcaveCoverage.Box
