import MathProofs.ThreeWiseSharp.SupportStability
import MathProofs.ThreeWiseSharp.LowStability
import MathProofs.ThreeWiseSharp.AbsGeometry

namespace MathProofs.ConcaveCoverage.Box
open scoped BigOperators
open Finset
open CorrelationGapAlmostIndependent
open CorrelationGapFinite (expect HasMarginals hit total single pointMix)
noncomputable section

theorem pointMix_single_value (x : RV) (i : I) :
    pointMix x (single i)=x i := by
  classical
  unfold pointMix
  rw [sum_eq_single i]
  · simp [CorrelationGapFinite.dirac]
  · intro j _ hj
    have h : single i≠single j := fun e => hj (single_injective e).symm
    simp [CorrelationGapFinite.dirac,h]
  · simp

theorem pointMix_outside_value (x : RV) (S : Bundle I) (hs : S∉singletonSet) :
    pointMix x S=0 := by
  classical
  unfold pointMix
  apply sum_eq_zero
  intro i _
  have h : S≠single i := fun e => hs ((in_singletonSet S).mpr ⟨i,e⟩)
  simp [CorrelationGapFinite.dirac,h]

theorem pointMix_distance (x y : RV) :
    lawDistance (pointMix x) (pointMix y)=(∑ i,|x i-y i|)/2 := by
  classical
  unfold lawDistance
  congr 1
  have hh : (∑ S : Bundle I, |pointMix x S-pointMix y S|)=
      (∑ S ∈ singletonSet, |pointMix x S-pointMix y S|)+
        (∑ S ∈ (univ : Finset (Bundle I)) \ singletonSet, |pointMix x S-pointMix y S|) := by
    rw [add_comm,Finset.sum_sdiff (subset_univ singletonSet)]
  rw [hh]
  have hz : (∑ S ∈ (univ : Finset (Bundle I)) \ singletonSet, |pointMix x S-pointMix y S|)=0 := by
    apply sum_eq_zero
    intro S hS
    rw [pointMix_outside_value x S (mem_sdiff.mp hS).2,pointMix_outside_value y S (mem_sdiff.mp hS).2]
    simp
  rw [hz,add_zero]
  have he :
      (∑ S ∈ singletonSet,|pointMix x S-pointMix y S|)=
        ∑ i : I,|pointMix x (single i)-pointMix y (single i)| := sum_image single_injective.injOn
  simpa only [pointMix_single_value] using he

theorem quarter_perturbation_TV (t : ℝ) :
    lawDistance (pointMix (nearQuarter t)) uniformSingleton=|t| := by
  unfold uniformSingleton
  rw [pointMix_distance]
  rw [Fin.sum_univ_four]
  change (|(1/4:ℝ)+t-1/4|+|(1/4:ℝ)-t-1/4|+|(1/4:ℝ)-1/4|+|(1/4:ℝ)-1/4|)/2=|t|
  rw [show (1/4:ℝ)+t-1/4=t by ring,show (1/4:ℝ)-t-1/4=-t by ring,sub_self,abs_zero,abs_neg]
  ring

theorem quarter_perturbation_hit (t : ℝ) :
    expect (pointMix (nearQuarter t)) (hit univ)=1 := by
  rw [CorrelationGapFinite.pointMix_hit]
  simp [Fin.sum_univ_four,nearQuarter] <;> linarith

theorem quarter_exact_deficit_and_distance (t : ℝ) (ht₀ : -1/4≤t) (ht₁ : t≤1/4)
    (d : ℝ) (hd : Best (nearQuarter t) d) :
    expect (shift (nearQuarter t) d) (hit univ) -
        (11/16:ℝ)*expect (pointMix (nearQuarter t)) (hit univ)= t^2/2 ∧
      lawDistance (pointMix (nearQuarter t)) uniformSingleton=|t| := by
  rw [quarter_perturbation_hit,mul_one]
  exact ⟨quarter_perturbation_score t ht₀ ht₁ d hd,quarter_perturbation_TV t⟩


theorem quarter_perturbation_box (t : ℝ) (ht₀ : -1/4≤t) (ht₁ : t≤1/4) :
    ∀ i,0≤nearQuarter t i ∧ nearQuarter t i≤1 := by
  intro i
  fin_cases i <;> simp [nearQuarter] <;> (try constructor) <;> norm_num <;> linarith

theorem quarter_perturbation_comparator (t : ℝ) (ht₀ : -1/4≤t) (ht₁ : t≤1/4) :
    HasMarginals (pointMix (nearQuarter t)) (nearQuarter t) := by
  refine ⟨?_,?_,?_⟩
  · intro S
    exact sum_nonneg (fun i _ => mul_nonneg (quarter_perturbation_box t ht₀ ht₁ i).1
      (CorrelationGapFinite.dirac_nonneg _ _))
  · rw [←CorrelationGapFinite.expect_const_one,CorrelationGapFinite.expect_pointMix]
    simp [Fin.sum_univ_four,nearQuarter] <;> linarith
  · intro i
    exact CorrelationGapFinite.pointMix_marginal (nearQuarter t) i

theorem square_root_order_sharp (ε : ℝ) (he : 0<ε) :
    ∃ (x : RV) (p : Unrestricted) (d : ℝ) (D : ℝ),
      (∀ i,0≤x i ∧ x i≤1) ∧ HasMarginals p x ∧ Best x d ∧ expect p (hit univ)=1 ∧
      D=expect (shift x d) (hit univ)-(11/16:ℝ)*expect p (hit univ) ∧
      0<D ∧ D<ε ∧ lawDistance p uniformSingleton=Real.sqrt (2*D) := by
  let t := min (1/8:ℝ) (ε/4)
  have ht : 0<t := lt_min (by norm_num) (by linarith)
  have ht1 : t≤1/8 := min_le_left _ _
  have ht2 : t≤ε/4 := min_le_right _ _
  let x := nearQuarter t
  have hx : ∀ i,0≤x i ∧ x i≤1 := quarter_perturbation_box t (by linarith) (by linarith)
  obtain ⟨T,q,hT,hm,rfl,_,_⟩ := attaining_shift x hx (by decide)
  let d := CorrelationGapFinite.productLaw x T
  have hd : Best x d := ⟨T,hT,rfl,hm⟩
  have ⟨hv,hl⟩ := quarter_exact_deficit_and_distance t (by linarith) (by linarith) d hd
  refine ⟨x,pointMix x,d,t^2/2,hx,quarter_perturbation_comparator t (by linarith) (by linarith),
    hd,quarter_perturbation_hit t,hv.symm,by positivity,?_,?_⟩
  · nlinarith only [ht2,he,mul_nonneg ht.le (sub_nonneg.mpr ht1)]
  · change lawDistance (pointMix (nearQuarter t)) uniformSingleton=_
    rw [hl,show (2:ℝ)*(t^2/2)=t^2 by ring,Real.sqrt_sq_eq_abs]

#print axioms quarter_exact_deficit_and_distance
#print axioms square_root_order_sharp
end
end MathProofs.ConcaveCoverage.Box
