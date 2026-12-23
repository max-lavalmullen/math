import MathProofs.ThreeWiseSharp.OddTVFiveSwitch
import Mathlib.Tactic.IntervalCases

namespace OddTVFive
open scoped BigOperators
open Finset Set
open OddTVBranch
open EvenTVBalance
open MathProofs.CorrelationGapAlmostIndependent
open MathProofs.CorrelationGapFinite (expect hit)
noncomputable section

theorem v31_decode (j : ℕ) (hj : j<4) (l w u v : ℝ) (F : Feasible 4 j l w u v) :
    0≤w-u ∧ w-u≤l ∧ l≤((4-j:ℕ):ℝ)/5 ∧
      levelScore 4 j w u v=v31 (j+1) l (w-u) := by
  let d := w-u
  have hbase : base 4=(1/5:ℝ) := by norm_num [base]
  have A := F.upperMass
  have B := F.lowerMass
  have hu := F.ua
  rw [hbase] at A B hu
  have Hd : 0≤d := sub_nonneg.mpr F.uw
  have J : (0:ℝ)≤j := by positivity
  have hD : d≤l := by unfold d; nlinarith only [A,mul_nonneg (show 0≤(j:ℝ)+1 by positivity) (sub_nonneg.mpr hu)]
  have hR : (0:ℝ)<((4-j:ℕ):ℝ) := by exact_mod_cast (show 0<4-j by omega)
  have hL : l≤((4-j:ℕ):ℝ)/5 := by
    nlinarith only [B,mul_nonneg hR.le F.vzero]
  have hj1 : (0:ℝ)<((j+1:ℕ):ℝ) := by positivity
  have hu' : (1/5:ℝ)+(l-d)/((j+1:ℕ):ℝ)=u := by
    have E : (l-d)/((j+1:ℕ):ℝ)=u-1/5 := by
      apply (div_eq_iff hj1.ne').mpr
      unfold d
      push_cast
      nlinarith only [A]
    rw [E]; ring
  have v' : (1/5:ℝ)-l/((4-j:ℕ):ℝ)=v := by
    have E : l/((4-j:ℕ):ℝ)=1/5-v := by
      apply (div_eq_iff hR.ne').mpr
      nlinarith only [B]
    rw [E]; ring
  refine ⟨Hd,hD,hL,?_⟩
  change levelScore 4 j w u v=v31 (j+1) l d
  unfold levelScore v31
  rw [show 5-(j+1)=4-j by omega,show j+1-1=j by omega,hu',v']
  unfold d
  dsimp; rw [add_sub_cancel]

theorem v31_encode (j : ℕ) (hj : j<4) (l d : ℝ) (hl : 0≤l) (hL : l≤((4-j:ℕ):ℝ)/5)
    (hd : 0≤d) (hD : d≤l) :
    ∃ w u v, Feasible 4 j l w u v ∧ levelScore 4 j w u v=v31 (j+1) l d := by
  let u := (1/5:ℝ)+(l-d)/((j+1:ℕ):ℝ)
  let w := u+d
  let v := (1/5:ℝ)-l/((4-j:ℕ):ℝ)
  have ha : base 4=(1/5:ℝ) := by norm_num [base]
  have hr : (0:ℝ)<((4-j:ℕ):ℝ) := by exact_mod_cast (show 0<4-j by omega)
  have hj1 : (1:ℝ)≤((j+1:ℕ):ℝ) := by exact_mod_cast (show 1≤j+1 by omega)
  have hu : base 4≤u := by
    unfold u
    rw [ha]
    exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hD) (by positivity))
  have hw : w≤1 := by
    have H := div_le_self (sub_nonneg.mpr hD) hj1
    have R : ((4-j:ℕ):ℝ)≤4 := by exact_mod_cast (Nat.sub_le 4 j)
    unfold w u
    linarith only [H,R,hL]
  have hv : 0≤v ∧ v≤base 4 := by
    unfold v
    rw [ha]
    exact ⟨sub_nonneg.mpr ((div_le_iff₀ hr).mpr (by linarith only [hL])),
      sub_le_self _ (div_nonneg hl hr.le)⟩
  refine ⟨w,u,v,⟨hj.le,hu.trans (le_add_of_nonneg_right hd),hw,hu,le_add_of_nonneg_right hd,hv.1,hv.2,?_,?_⟩,?_⟩
  · have hp : (0:ℝ)<((j+1:ℕ):ℝ) := by positivity
    have U := div_mul_cancel₀ (l-d) hp.ne'
    unfold w u
    rw [ha]
    push_cast at U ⊢
    nlinarith only [U]
  · unfold v
    rw [ha,sub_sub_cancel,mul_comm,div_mul_cancel₀ _ hr.ne']
  · unfold w u v levelScore v31
    rw [show 5-(j+1)=4-j by omega,show j+1-1=j by omega]

theorem phase_le_level (a b l : ℝ) (ha : a∈Set.Ioo (21/1000:ℝ) (22/1000))
    (hb : b∈Set.Ioo (51/500:ℝ) (13/125)) (hl : 0≤l) (hL : l≤4/5)
    (P₁ : ∀ t, 0≤t → t≤a → val1 t≤val2 t (arg2 t))
    (P₂ : ∀ t, a≤t → t≤3/5 → val2 t (arg2 t)≤val1 t)
    (P₃ : ∀ t, (1/50:ℝ)≤t → t≤b → val2 t (arg2 t)≤v31 3 t (rootArg3 t))
    (P₄ : ∀ t, b≤t → t≤2/5 → v31 3 t (rootArg3 t)≤val2 t (arg2 t))
    (j : ℕ) (hj : j<4) (w u v : ℝ) (F : Feasible 4 j l w u v) :
    fivePhase a b l ≤ levelScore 4 j w u v := by
  have T (w u v : ℝ) (F : Feasible 4 2 l w u v) :
      fivePhase a b l≤levelScore 4 2 w u v := by
    obtain ⟨hD₁,hD₂,hV,hE⟩:=v31_decode 2 (by decide) l w u v F
    rw [hE]
    exact phase_le_three a b l (w-u) ha hb hl (by simpa using hV) hD₁ hD₂ P₁ P₃
  interval_cases j
  · obtain ⟨_,_,_,hE⟩:=v31_decode 0 (by decide) l w u v F
    have E : v31 1 l (w-u)=v31 1 l l := by norm_num [v31]; ring
    rw [hE,E,agrees_val1]
    exact phase_le_one a b l ha hb hL P₂ P₄
  · obtain ⟨hD₁,hD₂,hV,hE⟩:=v31_decode 1 (by decide) l w u v F
    have hL' : l≤3/5 := by simpa using hV
    rw [hE,agrees_val2]
    exact (phase_le_two a b l ha hb hl hL' P₁ P₄).trans (exact_two_high l (w-u) hl hL' hD₁ hD₂)
  · exact T w u v F
  · obtain ⟨w',u',v',F',H⟩ := actual_four_high_dominated l w u v F
    exact (T w' u' v' F').trans H

theorem phase_level_witness (a b l : ℝ) (ha : a∈Set.Ioo (21/1000:ℝ) (22/1000))
    (hb : b∈Set.Ioo (51/500:ℝ) (13/125)) (hl : 0≤l) (hL : l≤4/5) :
    ∃ j w u v, Feasible 4 j l w u v ∧ levelScore 4 j w u v=fivePhase a b l := by
  have Z : ∃ j w u v, Feasible 4 j l w u v ∧ levelScore 4 j w u v=val1 l := by
    obtain ⟨w,u,v,F,E⟩ := v31_encode 0 (by decide) l l hl (by simpa using hL) hl le_rfl
    exact ⟨0,w,u,v,F,E.trans (agrees_val1 l)⟩
  have T (h : l≤3/5) :
      ∃ j w u v, Feasible 4 j l w u v ∧ levelScore 4 j w u v=val2 l (arg2 l) := by
    obtain ⟨hd,hD⟩:=arg2_in_range l hl h
    obtain ⟨w,u,v,F,E⟩ := v31_encode 1 (by decide) l (arg2 l) hl (by simpa using h) hd hD
    exact ⟨1,w,u,v,F,E.trans (agrees_val2 l (arg2 l))⟩
  unfold fivePhase
  by_cases A : l≤a
  · rw [if_pos A]; exact Z
  rw [if_neg A]
  by_cases B : l≤b
  · rw [if_pos B]; exact T (by linarith only [B,hb.2])
  rw [if_neg B]
  by_cases C : l≤2/5
  · rw [if_pos C]
    have S : 1/50≤l := by linarith only [lt_of_not_ge B,hb.1]
    obtain ⟨hd,hD⟩:=(rootArg3_spec l S C).1
    obtain ⟨w,u,v,F,E⟩ := v31_encode 2 (by decide) l (rootArg3 l) hl (by simpa using C) hd hD
    exact ⟨2,w,u,v,F,E⟩
  rw [if_neg C]
  by_cases D : l≤3/5
  · rw [if_pos D]; exact T D
  · rw [if_neg D]; exact Z

theorem exact_five_union_phases :
    ∃ a∈Set.Ioo (21/1000:ℝ) (22/1000), ∃ b∈Set.Ioo (51/500:ℝ) (13/125),
      p12 a=0 ∧ poly23 b=0 ∧ ∀ l : ℝ, 0≤l → l≤4/5 →
      (∀ x : Fin 5→ℝ, (∀ i,0≤x i ∧ x i≤1) → (∑ i,x i)=1 →
        halfVariation 5 x=l → ∃ q : Law (Fin 5), IsAlmostIndependent x q ∧
        fivePhase a b l≤expect q (hit univ)) ∧
      ∃ x : Fin 5→ℝ, (∀ i,0≤x i ∧ x i≤1) ∧ (∑ i,x i)=1 ∧ halfVariation 5 x=l ∧
        (∃ q : Law (Fin 5), IsAlmostIndependent x q ∧ expect q (hit univ)=fivePhase a b l) ∧
        ∀ q : Law (Fin 5), IsAlmostIndependent x q → expect q (hit univ)≤fivePhase a b l := by
  obtain ⟨a,ha,hqa,H₁,H₂⟩:=one_two_phase
  obtain ⟨b,hb,hqb,H₃,H₄⟩:=two_three_phase
  have hO : Odd (4+1) := ⟨2,by decide⟩
  refine ⟨a,ha,b,hb,hqa,hqb,fun l hl hL=>⟨?_,?_⟩⟩
  · intro x hx hs hv
    obtain ⟨k,_,hk⟩ := exists_max_image (Finset.univ : Finset (Fin 5)) x Finset.univ_nonempty
    have hk' : ∀ i,x i≤x k := fun i=>hk i (Finset.mem_univ i)
    obtain ⟨j,w,u,v,hj,F,H⟩ := level_lower_strict_count 4 (Or.inr le_rfl) x hx hs k hk' l hv
    have hj' : j<4 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have S := phase_le_level a b l ha hb hl hL H₁ H₂ H₃ H₄ j hj' w u v F
    obtain ⟨q,hq,E,_⟩ := odd_best_union_score 4 (by omega) hO x hx hs.le k hk'
    exact ⟨q,hq,(S.trans H).trans_eq E.symm⟩
  · obtain ⟨j,w,u,v,F,E⟩ := phase_level_witness a b l ha hb hl hL
    obtain ⟨x,hx,hs,hV,_,hM,hE⟩ := odd_level_attained 4 j l w u v F
    obtain ⟨q,hq,hQ,hall⟩ := odd_best_union_score 4 (by omega) hO x hx hs.le 0 hM
    have J := hQ.trans (hE.trans E)
    exact ⟨x,hx,hs,hV,⟨q,hq,J⟩,fun p hp=>(hall p hp).trans_eq J⟩

#print axioms exact_five_union_phases
end
end OddTVFive
