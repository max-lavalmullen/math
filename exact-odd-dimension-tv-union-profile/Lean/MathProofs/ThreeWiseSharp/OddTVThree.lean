import MathProofs.ThreeWiseSharp.OddTVExact
import Mathlib.Tactic.IntervalCases

namespace OddTVBranch
open scoped BigOperators
open Finset Set
open EvenTVBalance
open MathProofs.CorrelationGapAlmostIndependent
open MathProofs.CorrelationGapFinite (expect hit)
noncomputable section

def threeW (l : ℝ) : ℝ := if l<1/6 then 1/3+l else if l≤1/3 then 1/2 else 1/3+l
def threeProfile (l : ℝ) : ℝ := threeW l+(1-threeW l)^2

theorem level_two_eval (j : ℕ) (l w u v : ℝ) (hf : Feasible 2 j l w u v) :
    levelScore 2 j w u v=w+(1-w)^2 := by
  have F := hf.jle
  have H := hf.upperMass
  have K := hf.lowerMass
  interval_cases j <;> norm_num [levelScore,base] at H K ⊢ <;> nlinarith only [H,K,
    congrArg (fun t : ℝ => (1-w)*t) H,congrArg (fun t : ℝ => (1-w)*t) K]

theorem three_witness (l : ℝ) (hl : 0≤l) (hL : l≤2/3) :
    ∃ j u v, Feasible 2 j l (threeW l) u v := by
  have h_a : base 2=(1/3:ℝ) := by norm_num [base]
  have M : l≤((2-0:ℕ):ℝ)*base 2 := by simpa [h_a] using hL
  have W : right 2 l∈Icc (left 2 0 l) (right 2 l) := ⟨window_nonempty 2 0 l hl,le_rfl⟩
  have hp := window_to_feasible 2 0 (by omega) l (right 2 l) hl M W
  by_cases h : l<1/6
  · refine ⟨0,high 2 0 l (right 2 l),low 2 0 l,?_⟩
    rw [threeW,if_pos h]
    exact (show right 2 l=(1/3:ℝ)+l by rw [right,h_a]) ▸ hp
  · by_cases h' : l≤1/3
    · refine ⟨1,l+1/6,1/3-l,?_⟩
      rw [threeW,if_neg h,if_pos h']
      have hlow : (1/6:ℝ)≤l := le_of_not_gt h
      refine ⟨by decide,?_,by norm_num,?_,?_,?_,?_,?_,?_⟩ <;>
        norm_num [base] <;> linarith only [hl,hlow,h']
    · refine ⟨0,high 2 0 l (right 2 l),low 2 0 l,?_⟩
      rw [threeW,if_neg h,if_neg h']
      exact (show right 2 l=(1/3:ℝ)+l by rw [right,h_a]) ▸ hp

theorem three_min_level (j : ℕ) (l w u v : ℝ) (hf : Feasible 2 j l w u v) :
    threeProfile l≤levelScore 2 j w u v := by
  rw [level_two_eval j l w u v hf]
  unfold threeProfile threeW
  have hb : base 2=(1/3:ℝ) := by norm_num [base]
  obtain ⟨hw,hR⟩ := feasible_to_window 2 j l w u v hf
  by_cases h : l<1/6
  · rw [if_pos h]
    have A : w≤1/3+l := by simpa [right,hb] using hw.2
    have B : w+(1/3+l)≤1 := by linarith only [A,h]
    nlinarith only [mul_nonneg (sub_nonneg.mpr A) (sub_nonneg.mpr B)]
  · rw [if_neg h]
    by_cases h' : l≤1/3
    · rw [if_pos h']
      nlinarith only [sq_nonneg (w-(1/2:ℝ))]
    · rw [if_neg h']
      have hj0 : j=0 := by
        by_contra Ne0
        have Hj : (2-j:ℕ)≤1 := by omega
        have HJ : ((2-j:ℕ):ℝ)≤1 := by exact_mod_cast Hj
        rw [hb] at hR
        linarith only [hR,HJ,lt_of_not_ge h']
      have E := hf.upperMass
      rw [hj0,hb] at E
      simp at E
      have hw : w=(1/3:ℝ)+l := by linarith
      rw [hw]

theorem exact_three_union_profile (l : ℝ) (hl : 0≤l) (hL : l≤2/3) :
    (∀ x : Fin 3→ℝ, (∀ i,0≤x i ∧ x i≤1) → (∑ i,x i)=1 →
      halfVariation 3 x=l →
      ∃ q : Law (Fin 3), IsAlmostIndependent x q ∧ threeProfile l≤expect q (hit univ)) ∧
    ∃ x : Fin 3→ℝ, (∀ i,0≤x i ∧ x i≤1) ∧ (∑ i,x i)=1 ∧ halfVariation 3 x=l ∧
      (∃ q : Law (Fin 3), IsAlmostIndependent x q ∧ expect q (hit univ)=threeProfile l) ∧
      ∀ q : Law (Fin 3), IsAlmostIndependent x q → expect q (hit univ)≤threeProfile l := by
  have hO : Odd (2+1) := ⟨1,by decide⟩
  constructor
  · intro x hx hs hv
    obtain ⟨k,_,hk⟩ := exists_max_image (univ : Finset (Fin 3)) x univ_nonempty
    have hk' : ∀ i,x i≤x k := fun i=>hk i (mem_univ i)
    obtain ⟨j,u,v,F,J⟩ := odd_level_lower 2 (Or.inl rfl) x hx hs k hk' l hv
    obtain ⟨q,hq,E,_⟩ := odd_best_union_score 2 (by omega) hO x hx hs.le k hk'
    exact ⟨q,hq,((three_min_level j l (x k) u v F).trans J).trans_eq E.symm⟩
  · obtain ⟨j,u,v,F⟩ := three_witness l hl hL
    obtain ⟨x,hx,hs,hv,_,hm,hE⟩ := odd_level_attained 2 j l (threeW l) u v F
    obtain ⟨q,hq,hQ,hmax⟩ := odd_best_union_score 2 (by omega) hO x hx hs.le 0 hm
    have E : expect q (hit univ)=threeProfile l :=
      hQ.trans (hE.trans (level_two_eval j l (threeW l) u v F))
    exact ⟨x,hx,hs,hv,⟨q,hq,E⟩,fun p hp=>(hmax p hp).trans_eq E⟩

#print axioms exact_three_union_profile
end
end OddTVBranch
