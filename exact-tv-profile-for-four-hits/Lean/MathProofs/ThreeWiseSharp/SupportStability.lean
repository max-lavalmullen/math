import MathProofs.ThreeWiseEquality.ExactEquality

namespace MathProofs.ConcaveCoverage.Box
open scoped BigOperators
open Finset
open CorrelationGapAlmostIndependent
open CorrelationGapFinite (expect HasMarginals total hit single)
noncomputable section

def outsideSingleton (S : Bundle I) : ℝ := if ones S=1 then 0 else 1

theorem singleton_count_iff : ∀ S : Bundle I, ones S=1 ↔ ∃ i,S=single i := by
  decide +kernel

theorem outsideSingleton_pointwise (S : Bundle I) :
    outsideSingleton S ≤ (ones S:ℝ)+1-2*hit univ S := by
  rw [←truncatedRank_one]
  unfold outsideSingleton truncatedRank
  by_cases h₀ : ones S=0
  · simp [h₀]
  · by_cases h₁ : ones S=1
    · norm_num [h₁]
    · have h₂ : 2≤ones S := by omega
      have hR : (2:ℝ)≤(ones S:ℝ) := by exact_mod_cast h₂
      have hm : min 1 (ones S)=1 := min_eq_left (by omega)
      rw [if_neg h₁,hm]
      norm_num
      linarith only [hR]

theorem outside_singleton_le (x : RV) (p : Unrestricted) (hp : HasMarginals p x) :
    expect p outsideSingleton ≤ total x+1-2*expect p (hit univ) := by
  have h := sum_le_sum (fun (S : Bundle I) (_ : S∈univ) =>
    mul_le_mul_of_nonneg_left (outsideSingleton_pointwise S) (hp.nonneg S))
  change expect p outsideSingleton ≤ _
  apply h.trans
  simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,mul_one]
  rw [show (∑ S : Bundle I,p S * (ones S : ℝ)) = total x from count_expect x p hp,hp.mass]
  simp only [mul_left_comm (p _) (2:ℝ),←Finset.mul_sum]
  exact le_rfl

theorem outside_singleton_margin (x : RV) (p : Unrestricted) (hp : HasMarginals p x) :
    expect p outsideSingleton ≤ |total x-1|+2*(min (total x) 1-expect p (hit univ)) := by
  apply (outside_singleton_le x p hp).trans
  by_cases h : total x≤1
  · rw [abs_of_nonpos (by linarith),min_eq_left h]
    linarith
  · rw [abs_of_nonneg (by linarith),min_eq_right (by linarith)]
    linarith


def singletonSet : Finset (Bundle I) := univ.image single
def uniformSingleton : Unrestricted := CorrelationGapFinite.pointMix (fun _ : I => 1/4)
def lawDistance (p q : Unrestricted) : ℝ := (∑ S,|p S-q S|)/2

theorem single_injective : Function.Injective (single (I:=I)) := by decide +kernel

theorem in_singletonSet (S : Bundle I) : S∈singletonSet ↔ ∃ i,S=single i := by
  simp [singletonSet,eq_comm]

theorem uniformSingleton_value (S : Bundle I) :
    uniformSingleton S=if S∈singletonSet then 1/4 else 0 := by
  classical
  unfold uniformSingleton CorrelationGapFinite.pointMix
  by_cases h : S∈singletonSet
  · rw [if_pos h]
    obtain ⟨i,rfl⟩ := (in_singletonSet S).mp h
    rw [sum_eq_single i]
    · simp [CorrelationGapFinite.dirac]
    · intro j _ hj
      have hn : single i≠single j := fun e => hj (single_injective e).symm
      simp [CorrelationGapFinite.dirac,hn]
    · simp
  · rw [if_neg h]
    apply sum_eq_zero
    intro i _
    have hn : S≠single i := fun e => h ((in_singletonSet S).mpr ⟨i,e⟩)
    simp [CorrelationGapFinite.dirac,hn]

theorem singleton_mass_le {x : RV} {p : Unrestricted} (hp : HasMarginals p x) (i : I) :
    p (single i) ≤ x i := by
  rw [←hp.first i]
  unfold CorrelationGapFinite.marginal CorrelationGapFinite.expect
  have h : p (single i)=p (single i)*CorrelationGapFinite.bit (single i i) := by
    simp [single,CorrelationGapFinite.bit]
  rw [h]
  have hn (S : Bundle I) : 0≤p S*CorrelationGapFinite.bit (S i) := by
    apply mul_nonneg (hp.nonneg S)
    unfold CorrelationGapFinite.bit
    split <;> norm_num
  exact single_le_sum (f := fun S : Bundle I => p S*CorrelationGapFinite.bit (S i))
    (fun S _ => hn S) (mem_univ (single i))

theorem complement_mass (p : Unrestricted) :
    expect p outsideSingleton = ∑ S ∈ (univ : Finset (Bundle I)) \ singletonSet, p S := by
  classical
  have hh : (univ : Finset (Bundle I)) \ singletonSet = univ.filter (fun S => S∉singletonSet) := by
    ext S
    simp
  rw [hh,Finset.sum_filter]
  unfold CorrelationGapFinite.expect
  apply sum_congr rfl
  intro S _
  by_cases h : S∈singletonSet
  · simp [h,outsideSingleton,(singleton_count_iff S).mpr ((in_singletonSet S).mp h)]
  · have h' : ones S≠1 := fun e => h ((in_singletonSet S).mpr ((singleton_count_iff S).mp e))
    simp [h,outsideSingleton,h']

theorem distance_singleton_le (x : RV) (p : Unrestricted) (hp : HasMarginals p x) :
    lawDistance p uniformSingleton ≤ (total x-1)/2 + expect p outsideSingleton +
      (∑ i,|x i-1/4|)/2 := by
  classical
  let U := singletonSet
  have hsU : U ⊆ (univ : Finset (Bundle I)) := subset_univ _
  have hparts : (∑ S ∈ U,p S)+expect p outsideSingleton=1 := by
    rw [complement_mass]
    change (∑ S ∈ U,p S)+(∑ S ∈ (univ : Finset (Bundle I)) \ U,p S)=1
    rw [add_comm,Finset.sum_sdiff hsU,hp.mass]
  have hb : (∑ S ∈ U,p S)=∑ i : I,p (single i) := sum_image single_injective.injOn
  have hmass : (∑ i : I,p (single i))=1-expect p outsideSingleton := by
    linarith only [hparts,hb]
  have hdist : 2*lawDistance p uniformSingleton =
      (∑ i : I,|p (single i)-1/4|)+expect p outsideSingleton := by
    calc
      _ = ∑ S,|p S-uniformSingleton S| := by unfold lawDistance; ring
      _ = (∑ S ∈ U,|p S-uniformSingleton S|)+
        (∑ S ∈ (univ : Finset (Bundle I)) \ U,|p S-uniformSingleton S|) := by
          rw [add_comm,Finset.sum_sdiff hsU]
      _ = _ := by
        congr 1
        · calc
            _ = ∑ S ∈ U,|p S-1/4| := by
              apply sum_congr rfl
              intro S hS
              rw [uniformSingleton_value,if_pos hS]
            _ = _ := sum_image single_injective.injOn
        · rw [complement_mass]
          apply sum_congr rfl
          intro S hS
          rw [uniformSingleton_value,if_neg (mem_sdiff.mp hS).2,sub_zero,abs_of_nonneg (hp.nonneg S)]
  have hsum : (∑ i : I,|p (single i)-1/4|) ≤
      ∑ i : I,((x i-p (single i))+|x i-1/4|) := by
    apply sum_le_sum
    intro i _
    have hh : p (single i)-1/4=(p (single i)-x i)+(x i-1/4) := by ring
    rw [hh]
    have ht := abs_add_le (p (single i)-x i) (x i-1/4)
    rw [abs_of_nonpos (sub_nonpos.mpr (singleton_mass_le hp i)),neg_sub] at ht
    exact ht
  rw [sum_add_distrib,sum_sub_distrib,hmass] at hsum
  unfold total
  linarith only [hdist,hsum]

#print axioms singleton_count_iff
#print axioms outside_singleton_margin
#print axioms distance_singleton_le
end
end MathProofs.ConcaveCoverage.Box
