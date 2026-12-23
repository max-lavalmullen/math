import MathProofs.ThreeWiseEquality.SingletonSharp
import MathProofs.ThreeWiseEquality.StrictUnion

namespace MathProofs.ConcaveCoverage.Box
open scoped BigOperators
open Finset
open CorrelationGapAlmostIndependent
open CorrelationGapFinite (Admissible HasMarginals expect single empty pointMix dirac hit total)
noncomputable section

def ZeroPay (x : RV) (f : Bundle I → ℝ) : Prop :=
  f empty = 0 ∧ ∀ i,x i*f (single i)=0

theorem expect_nonneg_adm {x : RV} {p : Law I} {f : Bundle I → ℝ}
    (hp : HasMarginals p x) (hf : Admissible f) : 0 ≤ expect p f :=
  sum_nonneg (fun S _ => mul_nonneg (hp.nonneg S) (hf.1 S))

theorem singleton_pay_lower {x : RV} {p : Law I} {f : Bundle I → ℝ}
    (hp : HasMarginals p x) (hf : Admissible f) (i : I) :
    x i*f (single i) ≤ expect p f := by
  calc
    _ = ∑ S : Bundle I,p S*(CorrelationGapFinite.bit (S i)*f (single i)) := by
      rw [←hp.first i]
      unfold CorrelationGapFinite.marginal CorrelationGapFinite.expect
      rw [sum_mul]
      apply sum_congr rfl
      intro S _
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro S _
      apply mul_le_mul_of_nonneg_left _ (hp.nonneg S)
      cases hi : S i
      · simpa [hi,CorrelationGapFinite.bit] using hf.1 S
      · simp only [hi,CorrelationGapFinite.bit,if_true,one_mul]
        refine hf.2.1 _ _ (fun j hj => ?_)
        have hji : j=i := by simpa only [single,decide_eq_true_eq] using hj
        simpa only [hji] using hi

theorem value_zero_iff {x : RV} {p : Law I} {f : Bundle I → ℝ}
    (hp : HasMarginals p x) (hx : ∀ i,0≤x i) (hf : Admissible f) :
    expect p f=0 ↔ ZeroPay x f := by
  constructor
  · intro h
    have h0 : f empty ≤ expect p f := by
      calc
        _ = ∑ S : Bundle I,p S*f empty := by rw [←sum_mul,hp.mass,one_mul]
        _ ≤ _ := sum_le_sum fun S _ =>
          mul_le_mul_of_nonneg_left (hf.2.1 _ _ (by simp [CorrelationGapFinite.included,empty])) (hp.nonneg S)
    refine ⟨le_antisymm (by simpa [h] using h0) (hf.1 _),fun i => ?_⟩
    exact le_antisymm (by simpa [h] using singleton_pay_lower hp hf i)
      (mul_nonneg (hx i) (hf.1 _))
  · rintro ⟨h0,h⟩
    apply le_antisymm _ (expect_nonneg_adm hp hf)
    simpa [h] using CorrelationGapFinite.normalized_expect_upper hf h0 hp

theorem expect_pay_scale (p : Law I) (a : ℝ) (f : Bundle I → ℝ) :
    expect p (fun S => a*f S) = a*expect p f := by
  simp only [CorrelationGapFinite.expect,mul_sum]
  apply sum_congr rfl
  intro S _
  ring

theorem one_hit_law_unique (x : RV) (p : Law I) (hp : HasMarginals p x)
    (hs : total x=1) (hh : expect p (hit univ)=1) : p = pointMix x := by
  classical
  obtain ⟨hg,hm⟩ := positive_hit_at_one_singleton x p hp hs hh
  have inj : Function.Injective (single (I:=I)) := by decide +kernel
  funext S
  by_cases he : ∃ i, S=single i
  · obtain ⟨i,rfl⟩ := he
    rw [hm i]
    unfold pointMix
    rw [sum_eq_single i]
    · simp [dirac]
    · intro j _ hj
      have hn : single j≠single i := fun e => hj (inj e)
      simp [dirac,Ne.symm hn]
    · simp
  · have pz : p S=0 := by
      by_contra H
      exact he (hg S H)
    rw [pz,pointMix]
    symm
    apply sum_eq_zero
    intro i _
    have hh' : single i≠S := fun e => he ⟨i,e.symm⟩
    simp [dirac,Ne.symm hh']

#print axioms value_zero_iff
#print axioms one_hit_law_unique
end
end MathProofs.ConcaveCoverage.Box
