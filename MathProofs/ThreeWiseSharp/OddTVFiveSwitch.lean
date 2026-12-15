import MathProofs.ThreeWiseSharp.OddTVFiveThree
import MathProofs.ThreeWiseSharp.OddTVFiveDominance

namespace OddTVFive
open Set Finset
noncomputable section

theorem agrees_val1 (l : ℝ) : v31 1 l l=val1 l := by
  norm_num [v31,val1,OddTVBranch.candidate,OddTVBranch.levelScore,OddTVBranch.right,
    OddTVBranch.high,OddTVBranch.low,OddTVBranch.base]

theorem agrees_val2 (l d : ℝ) : v31 2 l d=val2 l d := by
  norm_num [v31,val2,w2,u2,lo2,OddTVBranch.levelScore]
  ring

def rootArg3 (l : ℝ) : ℝ :=
  if H : (1/50:ℝ)≤l ∧ l≤2/5 then Classical.choose (root_three l H.1 H.2) else 0

theorem rootArg3_spec (l : ℝ) (hl : 1/50≤l) (hL : l≤2/5) :
    rootArg3 l∈Set.Icc (0:ℝ) l ∧ q3 l (rootArg3 l)=0 ∧
      ∀ e∈Set.Icc 0 l,v31 3 l (rootArg3 l)≤v31 3 l e := by
  simpa only [rootArg3,dif_pos (And.intro hl hL)] using Classical.choose_spec (root_three l hl hL)

theorem two_three_phase :
    ∃ c∈Set.Ioo (51/500:ℝ) (13/125),
      poly23 c=0 ∧
      (∀ l, (1/50:ℝ)≤l → l≤c → val2 l (arg2 l)≤v31 3 l (rootArg3 l)) ∧
      (∀ l, c≤l → l≤2/5 → v31 3 l (rootArg3 l)≤val2 l (arg2 l)) := by
  obtain ⟨c,hc,hq,hleft,hright⟩ := poly23_unique_switch
  refine ⟨c,hc,hq,?_,?_⟩
  · intro l hl Hlc
    have hL : l≤2/5 := by linarith only [Hlc,hc.2]
    have hL' : l≤3/5 := by linarith
    obtain ⟨H1,H2,_⟩ := rootArg3_spec l hl hL
    rw [after_clip l hl hL']
    exact (difference_eq_sign l (rootArg3 l) (by linarith) H1.1 H2).1
      (polyB_pos_left l hl (Hlc.trans hc.2.le)).le (hleft l hl Hlc)
  · intro l Hlc hL
    have hl : 1/50≤l := by linarith only [hc.1,Hlc]
    have hL' : l≤3/5 := by linarith
    obtain ⟨H1,H2,_⟩ := rootArg3_spec l hl hL
    rw [after_clip l hl hL']
    exact (difference_eq_sign l (rootArg3 l) (by linarith) H1.1 H2).2 (hright l Hlc hL)

def fivePhase (a b l : ℝ) : ℝ :=
  if l≤a then val1 l else if l≤b then val2 l (arg2 l)
  else if l≤2/5 then v31 3 l (rootArg3 l)
  else if l≤3/5 then val2 l (arg2 l) else val1 l

theorem phase_le_one (a b l : ℝ) (ha : a∈Set.Ioo (21/1000:ℝ) (22/1000))
    (hb : b∈Set.Ioo (51/500:ℝ) (13/125)) (hL : l≤4/5)
    (H1 : ∀ t, a≤t → t≤3/5 → val2 t (arg2 t)≤val1 t)
    (H2 : ∀ t, b≤t → t≤2/5 → v31 3 t (rootArg3 t)≤val2 t (arg2 t)) :
    fivePhase a b l≤val1 l := by
  unfold fivePhase
  by_cases A : l≤a
  · rw [if_pos A]
  rw [if_neg A]
  by_cases B : l≤b
  · rw [if_pos B]
    exact H1 l (le_of_not_ge A) (by linarith only [B,hb.2])
  rw [if_neg B]
  by_cases C : l≤2/5
  · rw [if_pos C]
    exact (H2 l (le_of_not_ge B) C).trans (H1 l (le_of_not_ge A) (by linarith))
  rw [if_neg C]
  by_cases D : l≤3/5
  · rw [if_pos D]
    exact H1 l (le_of_not_ge A) D
  · rw [if_neg D]

theorem phase_le_two (a b l : ℝ) (ha : a∈Set.Ioo (21/1000:ℝ) (22/1000))
    (hb : b∈Set.Ioo (51/500:ℝ) (13/125)) (hl : 0≤l) (hL : l≤3/5)
    (H1 : ∀ t, 0≤t → t≤a → val1 t≤val2 t (arg2 t))
    (H2 : ∀ t, b≤t → t≤2/5 → v31 3 t (rootArg3 t)≤val2 t (arg2 t)) :
    fivePhase a b l≤val2 l (arg2 l) := by
  unfold fivePhase
  by_cases A : l≤a
  · rw [if_pos A]
    exact H1 l hl A
  rw [if_neg A]
  by_cases B : l≤b
  · rw [if_pos B]
  rw [if_neg B]
  by_cases C : l≤2/5
  · rw [if_pos C]; exact H2 l (le_of_not_ge B) C
  · rw [if_neg C,if_pos hL]

theorem phase_le_three (a b l d : ℝ) (ha : a∈Set.Ioo (21/1000:ℝ) (22/1000))
    (hb : b∈Set.Ioo (51/500:ℝ) (13/125)) (hl : 0≤l) (hL : l≤2/5) (hd : 0≤d) (hD : d≤l)
    (H1 : ∀ t, 0≤t → t≤a → val1 t≤val2 t (arg2 t))
    (H2 : ∀ t, (1/50:ℝ)≤t → t≤b → val2 t (arg2 t)≤v31 3 t (rootArg3 t)) :
    fivePhase a b l≤v31 3 l d := by
  by_cases S : l≤1/50
  · have L : l≤a := by linarith only [S,ha.1]
    rw [fivePhase,if_pos L,←agrees_val1]
    exact three_high_no_better_early l d hl S hd hD
  have S' : 1/50≤l := le_of_not_ge S
  have M := (rootArg3_spec l S' hL).2.2 d ⟨hd,hD⟩
  refine le_trans ?_ M
  unfold fivePhase
  by_cases A : l≤a
  · rw [if_pos A]
    exact (H1 l hl A).trans (H2 l S' (by linarith only [A,ha.2,hb.1]))
  rw [if_neg A]
  by_cases B : l≤b
  · rw [if_pos B]; exact H2 l S' B
  · rw [if_neg B,if_pos hL]

#print axioms two_three_phase
#print axioms phase_le_three
end
end OddTVFive
