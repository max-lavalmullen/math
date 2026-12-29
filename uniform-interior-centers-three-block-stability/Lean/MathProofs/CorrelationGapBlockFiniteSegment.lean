import Mathlib
namespace MathProofs.CorrelationGapBlockGridReduction
open Finset
noncomputable section
set_option maxHeartbeats 0

/-- Finite affine inequalities on an interval have a common solution if
each inequality meets the interval and every pair of opposite slopes
has compatible lower and upper endpoints. -/
theorem finite_segment_inequalities {I:Type*}[Fintype I] (A B:I→ℝ) (C T:ℝ)
    (hT:0≤ T)
    (lo:∀i,0≤ B i→A i-B i*T≤ C)
    (hi:∀i,B i≤ 0→A i≤ C)
    (pair:∀i j,0<B i→B j<0→(-B j)*A i+B i*A j≤(-B j+B i)*C):
    ∃t:ℝ,0≤ t∧t≤ T∧∀i,A i-B i*t≤ C:=by
  classical
  let pos:Finset I:=univ.filter (fun i=>0<B i)
  by_cases H:pos.Nonempty
  · obtain ⟨i,im,imax⟩:=Finset.exists_max_image pos (fun i=>(A i-C)/B i) H
    have I:0<B i:=by simpa [pos] using im
    have LB:(A i-C)/B i≤ T:=(div_le_iff₀ I).mpr (by linarith [lo i I.le])
    let t:=max 0 ((A i-C)/B i)
    refine ⟨t,le_max_left _ _,max_le hT LB,?_⟩
    intro j
    rcases lt_trichotomy (B j) 0 with J|J|J
    · have hJ:0< -B j:=neg_pos.mpr J
      have U:0≤ (C-A j)/(-B j):=div_nonneg (sub_nonneg.mpr (hi j J.le)) hJ.le
      have V:(A i-C)/B i≤(C-A j)/(-B j):=by
        apply (div_le_div_iff₀ I hJ).mpr
        have P:=pair i j I J
        linarith only [P]
      have W:t≤ (C-A j)/(-B j):=max_le U V
      have E: t*(-B j)≤C-A j:=(le_div_iff₀ hJ).mp W
      linarith only [E]
    · simpa [J] using hi j J.le
    · have jm:j∈pos:=by simp [pos,J]
      have E:(A j-C)/B j≤t:=(imax j jm).trans (le_max_right _ _)
      have V:A j-C≤t*B j:=(div_le_iff₀ J).mp E
      linarith only [V]
  · refine ⟨0,le_rfl,hT,?_⟩
    intro i
    have N:B i≤0:=by
      by_contra P
      exact H ⟨i,by simp [pos,lt_of_not_ge P]⟩
    simpa using hi i N

#print axioms finite_segment_inequalities
end
end MathProofs.CorrelationGapBlockGridReduction
