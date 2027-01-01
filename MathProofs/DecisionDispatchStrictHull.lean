import MathProofs.DecisionDispatchHullExact
namespace DecisionDispatch
open Finset
noncomputable section
variable {S:Type} [Fintype S] [DecidableEq S]
/-- A dual supporting line for any upper bound on all straddling chords. -/
theorem chord_supporting_line (x g:S→ℝ) (m B:ℝ) (high:∃ i,m<x i)
    (upper:∀ z,admissiblePair x m z→chordScore x g m z≤B):
    ∃ t:ℝ,∀ i,g i≤B+t*(x i-m) := by
  classical
  let A:=univ.filter (fun i=>m<x i)
  have AN:A.Nonempty:=by obtain ⟨i,hi⟩:=high;exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨j,hj,H⟩:=exists_max_image A (fun i=>(g i-B)/(x i-m)) AN
  have hj':m<x j:=(mem_filter.mp hj).2
  let t:ℝ:=(g j-B)/(x j-m)
  refine ⟨t,?_⟩
  intro i
  rcases lt_trichotomy (x i) m with h|h|h
  · have C:=upper (i,j) ⟨h.le,hj'.le⟩
    have pos:0<x j-x i:=by linarith
    have ne:x i≠x j:=ne_of_lt (h.trans hj')
    simp only [chordScore,Prod.fst,Prod.snd,if_neg ne] at C
    have D:=(div_le_iff₀ pos).mp C
    have E:(x j-m)*(g i-B)≤(x i-m)*(g j-B):=by nlinarith
    unfold t
    have P:0<x j-m:=by linarith
    have G:(g i-B)≤(x i-m)*(g j-B)/(x j-m):=(le_div_iff₀ P).mpr (by linarith [E])
    calc
      g i ≤ B+(x i-m)*(g j-B)/(x j-m):=by linarith
      _ = _ := by ring
  · have C:=upper (i,i) ⟨h.le,h.symm.le⟩
    have G:g i≤B:=by simpa [chordScore] using C
    simpa [h] using G
  · have C:=H i (mem_filter.mpr ⟨mem_univ _,h⟩)
    have P:0<x i-m:=by linarith
    have D:=(div_le_iff₀ P).mp C
    change g i-B≤t*(x i-m) at D
    linarith
/-- With positive mass at every table entry, equality in the chord bound
requires that the whole score table lie on one affine line. -/
theorem strict_chord_unless_affine (x g p:S→ℝ) (m B:ℝ)
    (pn:∀ i,0<p i) (ps:∑ i,p i=1) (pm:∑ i,p i*x i=m)
    (high:∃ i,m<x i)
    (upper:∀ z,admissiblePair x m z→chordScore x g m z≤B)
    (nonaffine:¬∃ t:ℝ,∀ i,g i=B+t*(x i-m)):
    (∑ i,p i*g i)<B := by
  obtain ⟨t,H⟩:=chord_supporting_line x g m B high upper
  have strict:∃ i,g i<B+t*(x i-m):=by
    by_contra! h
    exact nonaffine ⟨t,fun i=>le_antisymm (H i) (h i)⟩
  obtain ⟨i,hi⟩:=strict
  calc
    _ < ∑ j,p j*(B+t*(x j-m)) := by
      apply sum_lt_sum
      · intro j _;exact mul_le_mul_of_nonneg_left (H j) (pn j).le
      · exact ⟨i,mem_univ _,mul_lt_mul_of_pos_left hi (pn i)⟩
    _=B:=by
      calc
        _ = ∑ j,(p j*B+t*(p j*x j-p j*m)) := by
          apply sum_congr rfl;intro j _;ring
        _ = _ := by
          rw [sum_add_distrib,←sum_mul,ps,one_mul,←mul_sum,sum_sub_distrib,pm,←sum_mul,ps,one_mul,sub_self,mul_zero,add_zero]
#print axioms chord_supporting_line
#print axioms strict_chord_unless_affine
end
end DecisionDispatch
