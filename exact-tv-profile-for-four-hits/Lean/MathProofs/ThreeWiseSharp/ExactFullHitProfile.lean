import Mathlib.Tactic.FunProp
import MathProofs.ThreeWiseSharp.OptimalL1TV

namespace ThreeWiseStability
open scoped BigOperators
open Finset
noncomputable section

theorem cubic_outer_L1 (y : Fin 4→ℝ) (hy : ∀ i,-(1/4:ℝ)≤y i)
    (hs : ∑ i,y i=0) (hOuter : 1/2 < (∑ i,|y i|)/2) :
    let L := (∑ i,|y i|)/2
    L^2/3+(8/27:ℝ)*L^3 ≤ ∑ i,centeredLoss (1/4) (y i) := by
  classical
  dsimp only
  let P := (univ : Finset (Fin 4)).filter (fun i=>0≤y i)
  let N := (univ : Finset (Fin 4)).filter (fun i=>¬(0≤y i))
  let L := ∑ i∈P,y i
  have hN : (∑ i∈N,y i)=-L := by
    have H := sum_filter_add_sum_filter_not (s:=univ) (p:=fun i : Fin 4=>0≤y i) (f:=y)
    change L+(∑ i∈N,y i)=∑ i,y i at H
    linarith only [H,hs]
  have hcard : P.card+N.card=4 := by
    have H := sum_filter_add_sum_filter_not (s:=(univ : Finset (Fin 4)))
      (p:=fun i=>0≤y i) (f:=fun _ : Fin 4 => (1:ℕ))
    simpa [P,N] using H
  have hsplit : (∑ i∈P,centeredLoss (1/4) (y i))+(∑ i∈N,centeredLoss (1/4) (y i))=
      ∑ i,centeredLoss (1/4) (y i) :=
    sum_filter_add_sum_filter_not (s:=univ) (p:=fun i : Fin 4=>0≤y i) (f:=fun i=>centeredLoss (1/4) (y i))
  have hAbs : (∑ i,|y i|)/2=L := by
    have HA := sum_filter_add_sum_filter_not (s:=univ) (p:=fun i : Fin 4=>0≤y i) (f:=fun i=>|y i|)
    change (∑ i∈P,|y i|)+(∑ i∈N,|y i|)=∑ i,|y i| at HA
    have hp : (∑ i∈P,|y i|)=L :=
      sum_congr rfl (fun i hi=>abs_of_nonneg (mem_filter.mp hi).2)
    have hn : (∑ i∈N,|y i|)=L := by
      calc
        _ = ∑ i∈N,-y i := sum_congr rfl (fun i hi=>abs_of_nonpos (le_of_not_ge (mem_filter.mp hi).2))
        _ = L := by rw [sum_neg_distrib,hN,neg_neg]
    linarith only [HA,hp,hn]
  rw [hAbs] at hOuter ⊢
  have hp0 : 0<P.card := by
    by_contra! H
    have hu : P=∅ := card_eq_zero.mp (by omega)
    have hz : L=0 := by simp [L,hu]
    linarith only [hOuter,hz]
  have hNcap : (-(1/4:ℝ))*(N.card:ℝ)≤-L := by
    have H := sum_le_sum (fun i (_ : i∈N)=>hy i)
    simpa [sum_const,nsmul_eq_mul,mul_comm,hN] using H
  have hN3 : N.card=3 := by
    by_contra H
    have hh : N.card≤2 := by omega
    have hf : (N.card:ℝ)≤2 := by exact_mod_cast hh
    linarith only [hNcap,hf,hOuter]
  have hP1 : P.card=1 := by omega
  have hNP : 0<N.card := by omega
  have HP := group_centered (1/4) (by norm_num) y P hy hp0
  have HN := group_centered (1/4) (by norm_num) y N hy hNP
  change (P.card:ℝ)*centeredLoss (1/4) (L/(P.card:ℝ))≤_ at HP
  rw [hN] at HN
  rw [←hsplit]
  simp only [centeredLoss]
  norm_num [centeredLoss,hP1] at HP
  norm_num [centeredLoss,hN3] at HN
  nlinarith only [HP,HN]

end
end ThreeWiseStability

namespace MathProofs.ConcaveCoverage.Box
open scoped BigOperators
open Finset
open CorrelationGapAlmostIndependent
open CorrelationGapFinite (expect HasMarginals hit total pointMix)
noncomputable section

def fullHitProfile (L : ℝ) : ℝ := if L≤1/2 then L^2/4 else L^2/3+(8/27:ℝ)*L^3

theorem total_one_full_hit_profile_lower {x : RV} {d : ℝ} (hx : ∀ i,0≤x i ∧ x i≤1)
    (hd : Best x d) (hs : total x=1) :
    fullHitProfile (lawDistance (pointMix x) uniformSingleton) ≤
      expect (shift x d) (hit univ)-11/16 := by
  let L := lawDistance (pointMix x) uniformSingleton
  by_cases h : L≤1/2
  · unfold fullHitProfile
    rw [if_pos h]
    exact total_one_sharp_L1 hx hd hs
  · have hL : L=(∑ i,|x i-1/4|)/2 := pointMix_distance x (fun _=>1/4)
    have hsum : ∑ i,(x i-1/4)=0 := by
      rw [sum_sub_distrib]
      have h := show (∑ i : I,(1/4:ℝ))=1 by norm_num
      rw [h,show (∑ i,x i)=1 from hs,sub_self]
    have hu (i : I) : -(1/4:ℝ)≤x i-1/4 := by linarith only [(hx i).1]
    have H := ThreeWiseStability.cubic_outer_L1 (fun i=>x i-1/4) hu hsum (hL ▸ lt_of_not_ge h)
    have his0 : (x 0-1/4)+(x 1-1/4)+(x 2-1/4)+(x 3-1/4)=0 := by
      simpa only [Fin.sum_univ_four] using hsum
    have hc := ThreeWiseStability.centeredIdentity (1/4) (x 0-1/4) (x 1-1/4) (x 2-1/4) (x 3-1/4) his0
    rw [show (1/4:ℝ)+(x 0-1/4)=x 0 by ring,show (1/4:ℝ)+(x 1-1/4)=x 1 by ring,
        show (1/4:ℝ)+(x 2-1/4)=x 2 by ring,show (1/4:ℝ)+(x 3-1/4)=x 3 by ring] at hc
    unfold fullHitProfile
    rw [if_neg h]
    change L^2/3+(8/27:ℝ)*L^3≤_
    rw [hL,best_full_low_score hx hd hs.le]
    simp only [Fin.sum_univ_four,ParityBalance.gapScore,Fin.prod_univ_four]
    simp only [Fin.sum_univ_four,ThreeWiseStability.centeredLoss] at H
    norm_num [ThreeWiseStability.low] at hc
    nlinarith only [hc,H]


def outerQuarter (L : ℝ) : RV := ![1/4+L,1/4-L/3,1/4-L/3,1/4-L/3]

theorem outerQuarter_box (L : ℝ) (h₀ : 0≤L) (h₁ : L≤3/4) :
    ∀ i,0≤outerQuarter L i ∧ outerQuarter L i≤1 := by
  intro i
  fin_cases i <;> simp [outerQuarter] <;> (try constructor) <;> norm_num <;> linarith

theorem outerQuarter_total (L : ℝ) : total (outerQuarter L)=1 := by
  simp [total,Fin.sum_univ_four,outerQuarter] <;> linarith

theorem outerQuarter_exact (L : ℝ) (h₀ : 0≤L) (h₁ : L≤3/4)
    (d : ℝ) (hd : Best (outerQuarter L) d) :
    expect (shift (outerQuarter L) d) (hit univ)-11/16=L^2/3+(8/27:ℝ)*L^3 ∧
    lawDistance (pointMix (outerQuarter L)) uniformSingleton=L := by
  constructor
  · rw [best_full_low_score (outerQuarter_box L h₀ h₁) hd (outerQuarter_total L).le]
    simp [ParityBalance.gapScore,Fin.prod_univ_four,outerQuarter]
    ring
  · unfold uniformSingleton
    rw [pointMix_distance,Fin.sum_univ_four]
    change (|(1/4:ℝ)+L-1/4|+|(1/4:ℝ)-L/3-1/4|+
      |(1/4:ℝ)-L/3-1/4|+|(1/4:ℝ)-L/3-1/4|)/2=L
    rw [show (1/4:ℝ)+L-1/4=L by ring,show (1/4:ℝ)-L/3-1/4=-(L/3) by ring,
      abs_neg,abs_of_nonneg h₀,abs_of_nonneg (by positivity : 0≤L/3)]
    ring

theorem exact_full_hit_profile_attains (L : ℝ) (h₀ : 0≤L) (h₁ : L≤3/4) :
    ∃ (x : RV) (d : ℝ), (∀ i,0≤x i ∧ x i≤1) ∧ total x=1 ∧ Best x d ∧
      HasMarginals (pointMix x) x ∧ lawDistance (pointMix x) uniformSingleton=L ∧
      expect (shift x d) (hit univ)-11/16=fullHitProfile L := by
  by_cases hm : L≤1/2
  · let t:=L/2
    let x:=quarterPair t
    have ht₀ : -1/4≤t := by dsimp [t]; linarith
    have ht₁ : t≤1/4 := by dsimp [t]; linarith
    have hx := quarterPair_box t ht₀ ht₁
    obtain ⟨T,q,hT,hTmin,rfl,_,_⟩ := attaining_shift x hx (by decide)
    let d := CorrelationGapFinite.productLaw x T
    have hd : Best x d := ⟨T,hT,rfl,hTmin⟩
    have ⟨ha,hb⟩ := quarterPair_exact t ht₀ ht₁ d hd
    have ht : 0≤t := by dsimp [t]; positivity
    rw [abs_of_nonneg ht] at hb
    have hc : expect (pointMix x) (hit univ)=1 := by
      rw [CorrelationGapFinite.pointMix_hit]
      simpa [total,x] using quarterPair_total t
    change expect (shift x d) (hit univ)-(11/16:ℝ)*
      expect (pointMix x) (hit univ)=t^2 at ha
    rw [hc,mul_one] at ha
    refine ⟨x,d,hx,quarterPair_total t,hd,quarterPair_comparator t ht₀ ht₁,?_,?_⟩
    · change lawDistance (pointMix (quarterPair t)) uniformSingleton=L
      rw [hb]; unfold t; ring
    · rw [ha,fullHitProfile,if_pos hm]; unfold t; ring
  · let x:=outerQuarter L
    have hx := outerQuarter_box L h₀ h₁
    obtain ⟨T,q,hT,hTmin,rfl,_,_⟩ := attaining_shift x hx (by decide)
    let d := CorrelationGapFinite.productLaw x T
    have hd : Best x d := ⟨T,hT,rfl,hTmin⟩
    have ⟨ha,hb⟩ := outerQuarter_exact L h₀ h₁ d hd
    have hcomp : HasMarginals (pointMix x) x := by
      refine ⟨?_,?_,?_⟩
      · intro S
        exact sum_nonneg (fun i _=>mul_nonneg (hx i).1 (CorrelationGapFinite.dirac_nonneg _ _))
      · rw [←CorrelationGapFinite.expect_const_one,CorrelationGapFinite.expect_pointMix]
        simpa [total,x] using outerQuarter_total L
      · exact CorrelationGapFinite.pointMix_marginal x
    refine ⟨x,d,hx,outerQuarter_total L,hd,hcomp,hb,?_ ⟩
    unfold fullHitProfile
    rw [if_neg hm]
    exact ha


theorem full_hit_profile_jump :
    fullHitProfile (1/2)=1/16 ∧
      Filter.Tendsto fullHitProfile (nhdsWithin (1/2:ℝ) (Set.Ioi (1/2))) (nhds (13/108)) := by
  refine ⟨by norm_num [fullHitProfile],?_⟩
  let g : ℝ→ℝ := fun L=>L^2/3+(8/27:ℝ)*L^3
  have ht : ContinuousAt g (1/2:ℝ) := by
    unfold g
    fun_prop
  have hm : Filter.Tendsto g (nhds (1/2:ℝ)) (nhds (13/108:ℝ)) := by
    have hg : g (1/2:ℝ)=(13/108:ℝ) := by norm_num [g]
    change Filter.Tendsto g (nhds (1/2:ℝ)) (nhds (g (1/2:ℝ))) at ht
    rw [hg] at ht
    exact ht
  have he : fullHitProfile =ᶠ[nhdsWithin (1/2:ℝ) (Set.Ioi (1/2))] g := by
    filter_upwards [self_mem_nhdsWithin] with L hL
    exact if_neg (not_le.mpr hL)
  exact (Filter.tendsto_congr' he).2 (hm.mono_left nhdsWithin_le_nhds)


theorem singleton_total_variation_range (x : RV) (hx : ∀ i,0≤x i) (hs : total x=1) :
    lawDistance (pointMix x) uniformSingleton≤3/4 := by
  have hh : ∃ j : I,1/4≤x j := by
    by_contra! h
    have hsum : x 0+x 1+x 2+x 3=1 := by simpa [total,Fin.sum_univ_four] using hs
    linarith only [hsum,h 0,h 1,h 2,h 3]
  obtain ⟨j,hj⟩:=hh
  have H : (∑ i,|x i-1/4|) ≤ ∑ i,(x i+1/4-(if i=j then (1/2:ℝ) else 0)) := by
    apply sum_le_sum
    intro i _
    by_cases hi : i=j
    · subst i
      rw [if_pos rfl,abs_of_nonneg (sub_nonneg.mpr hj)]
      linarith
    · rw [if_neg hi,sub_zero]
      have h := abs_add_le (x i) (-(1/4:ℝ))
      simpa only [sub_eq_add_neg,abs_of_nonneg (hx i),abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤1/4)] using h
  have C : (∑ i : I,(1/4:ℝ))=1 := by norm_num
  rw [sum_sub_distrib,sum_add_distrib,show (∑ i,x i)=1 from hs,C] at H
  simp at H
  unfold uniformSingleton
  rw [pointMix_distance]
  linarith only [H]

theorem normalized_full_cone_exact_sqrt_bound (x : RV) (hx : ∀ i,0≤x i ∧ x i≤1)
    (d : ℝ) (hd : Best x d) (p : Unrestricted) (hp : HasMarginals p x)
    (f : Payoff) (hf : CorrelationGapFinite.Admissible f)
    (hz : f CorrelationGapFinite.empty=0) (hOne : expect p f=1)
    (D : ℝ) (hD : D=expect (shift x d) f-11/16) (hSmall : D<separationNumerator) :
    let η := D/(1-D/separationNumerator)
    lawDistance p uniformSingleton≤2*Real.sqrt η+((128/5:ℝ)+32/11)*η := by
  obtain ⟨w,hw,he⟩ := normalized_ray_expansion f hf hz
  exact normalized_ray_exact_sqrt_bound x hx d hd p hp w hw f he hOne D hD hSmall

#print axioms ThreeWiseStability.cubic_outer_L1
#print axioms total_one_full_hit_profile_lower
#print axioms exact_full_hit_profile_attains
#print axioms full_hit_profile_jump
#print axioms singleton_total_variation_range
#print axioms normalized_full_cone_exact_sqrt_bound
end
end MathProofs.ConcaveCoverage.Box
