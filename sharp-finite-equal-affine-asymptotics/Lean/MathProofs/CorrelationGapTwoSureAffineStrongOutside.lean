import MathProofs.CorrelationGapTwoSureAffineBoxCertificate
namespace MathProofs.TwoSureAffineEnvelope
open Finset MeasureTheory intervalIntegral Set
open scoped Interval
noncomputable section
set_option maxHeartbeats 0

theorem strong_half (r d v:ℝ)(r0:0≤r):strongTent r d v≤r/2:=by
  unfold strongTent
  apply max_le (by linarith)
  have A:=min_le_left d (min (r-d) (min (2*(v-r)) (v-r+pos (d-r/2))))
  have B: min d (min (r-d) (min (2*(v-r)) (v-r+pos (d-r/2))))≤r-d:=
    (min_le_right _ _).trans (min_le_left _ _)
  linarith only [A,B]

theorem strong_zero_large_d (r d v:ℝ)(rd:r≤d):strongTent r d v=0:=by
  unfold strongTent
  have B: min d (min (r-d) (min (2*(v-r)) (v-r+pos (d-r/2))))≤r-d:=
    (min_le_right _ _).trans (min_le_left _ _)
  exact max_eq_left (by linarith)

theorem strong_all (K:BoxBound ⟨0,1,0,3/2⟩)
    (as:List ℝ)(A:∀a∈as,0≤a)(S:as.sum=1)(d v:ℝ)(d0:0≤d)(dv:d≤v):
    (∫ p in (0:ℝ)..1,2*p*bernAvg p as (fun r=>strongTent r d v))<
      (173/1000:ℝ)*(1/2+v):=by
  have v0:=d0.trans dv
  by_cases D:d≤1
  · by_cases V:v≤3/2
    · apply K as A S d v
      exact ⟨by simpa using d0,by simpa using D,by simpa using v0,by norm_num;exact V⟩
    · have C:=weighted_line_bound as A S (fun r=>strongTent r d v)
        ((1/2,0):Line) 0 1 0 (by norm_num) (by norm_num) le_rfl (by
          intro r hr
          have H:=strong_half r d v hr.1
          change strongTent r d v≤line ((1/2,0):Line) r+0
          unfold line
          linarith only [H])
      norm_num [lineArea] at C
      linarith only [C,V]
  · have C:=weighted_line_bound as A S (fun r=>strongTent r d v)
      ((0,0):Line) 0 1 0 (by norm_num) (by norm_num) le_rfl (by
        intro r hr
        change strongTent r d v≤line ((0,0):Line) r+0
        rw [strong_zero_large_d r d v (by linarith [hr.2])]
        simp [line])
    norm_num [lineArea] at C
    linarith only [C,v0]

#print axioms strong_all
end
end MathProofs.TwoSureAffineEnvelope
