import MathProofs.CorrelationGapBlockEndpointDistanceAll
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000

/-- Exact optimum of the worst nearest-optimal-law TV distance at a fixed
coverage deficit, stated using actual feasible membership laws. -/
def ExactDistanceAtGap (L:ℕ)(g d:ℝ):Prop:=
  (∀q:Law (Ground 3 L),IsPI q (fun _=>1/3)→threeOpt L-expect q coverage=g→
    ∃q':Law (Ground 3 L),IsPI q' (fun _=>1/3)∧expect q' coverage=threeOpt L∧
      tvDistance (gridProb q) (gridProb q')≤d)∧
  ∃q:Law (Ground 3 L),IsPI q (fun _=>1/3)∧threeOpt L-expect q coverage=g∧
    ∀q':Law (Ground 3 L),IsPI q' (fun _=>1/3)→expect q' coverage=threeOpt L→
      d≤tvDistance (gridProb q) (gridProb q')

/-- Starting at the largest equality distance D, the next right segment
has a strictly smaller positive slope. -/
def SharpNextSegment (L:ℕ)(K D s:ℝ):Prop:=
  SharpDistanceRange L K D∧0<K∧0<D∧0<s∧s<K∧
  ∃ε:ℝ,0<ε∧∀g:ℝ,D/K≤g→g≤D/K+ε→
     ExactDistanceAtGap L g (D+s*(g-D/K))

theorem exact_at_gap_from_fixed {L:ℕ}(p:SortedGrid L→ℝ)(K g d:ℝ)
    (H:∀q:Law (Ground 3 L),IsPI q (fun _=>1/3)→
        tvDistance (gridProb q) p≤K*(threeOpt L-expect q coverage))
    (O:∃q:Law (Ground 3 L),IsPI q (fun _=>1/3)∧expect q coverage=threeOpt L∧gridProb q=p)
    (U:∀q:Law (Ground 3 L),IsPI q (fun _=>1/3)→threeOpt L-expect q coverage=g→
      tvDistance (gridProb q) p≤d)
    (E:∃q:Law (Ground 3 L),IsPI q (fun _=>1/3)∧threeOpt L-expect q coverage=g∧
      tvDistance (gridProb q) p=d):ExactDistanceAtGap L g d:=by
  constructor
  · intro q hq G
    obtain ⟨q',hq',O',P⟩:=O
    exact ⟨q',hq',O',by rw [P];exact U q hq G⟩
  · obtain ⟨q,hq,G,D⟩:=E
    refine ⟨q,hq,G,?_⟩
    intro q' hq' O'
    have V:=H q' hq'
    rw [O',sub_self,mul_zero] at V
    rw [tv_zero_of_nonpos _ _ V,D]

theorem next_segment_from_fixed {L:ℕ}(K D s m γ B G0 η:ℝ)(p:SortedGrid L→ℝ)
    (R:SharpDistanceRange L K D)(hK:0<K)(hD:0<D)(hs:0<s)(hs':s<K)
    (hm:0<m)(he:0<η)(H0:G0=m*(D/K))(Hs:s=γ*m)(HD:γ*G0+B=D)
    (H:∀q:Law (Ground 3 L),IsPI q (fun _=>1/3)→
        tvDistance (gridProb q) p≤K*(threeOpt L-expect q coverage))
    (O:∃q:Law (Ground 3 L),IsPI q (fun _=>1/3)∧expect q coverage=threeOpt L∧gridProb q=p)
    (A:∀ G:ℝ,G0≤G→G≤G0+η→
      (∀q:Law (Ground 3 L),IsPI q (fun _=>1/3)→m*(threeOpt L-expect q coverage)=G→
        tvDistance (gridProb q) p≤γ*G+B)∧
      ∃q:Law (Ground 3 L),IsPI q (fun _=>1/3)∧m*(threeOpt L-expect q coverage)=G∧
        tvDistance (gridProb q) p=γ*G+B):
    SharpNextSegment L K D s:=by
  refine ⟨R,hK,hD,hs,hs',η/m,div_pos he hm,?_⟩
  intro g h h'
  have hg:G0≤m*g:=by rw [H0];exact mul_le_mul_of_nonneg_left h hm.le
  have hg':m*g≤G0+η:=by
    have V:=mul_le_mul_of_nonneg_left h' hm.le
    have E:m*(η/m)=η:=by field_simp [hm.ne']
    rw [mul_add,E,←H0] at V
    exact V
  have E:γ*(m*g)+B=D+s*(g-D/K):=by
    rw [H0] at HD
    rw [Hs]
    nlinarith only [HD]
  obtain ⟨U,⟨q,hq,G,F⟩⟩:=A (m*g) hg hg'
  apply exact_at_gap_from_fixed p K g _ H O
  · intro v hv Hv
    rw [←E]
    exact U v hv (by rw [Hv])
  · refine ⟨q,hq,?_,?_⟩
    · exact (mul_left_cancel₀ hm.ne' G)
    · rw [←E]
      exact F

#print axioms exact_at_gap_from_fixed
#print axioms next_segment_from_fixed
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly
