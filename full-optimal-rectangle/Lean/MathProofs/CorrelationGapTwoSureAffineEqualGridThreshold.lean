import MathProofs.CorrelationGapTwoSureAffineEqualGridDifferences
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0

def gapStep (k q:ℕ)(r:ℝ):ℝ:=
    ((1/2-r)*countNorm k-((q:ℝ)+1)*((q:ℝ)+2)/2-
        (1-r)*countTri (k-q/2))/2

/-- Exact necessary and sufficient two-neighbor conditions for the
lower sure coordinate, with strict monotonicity of its increments. -/
theorem lower_neighbor_threshold (k p:ℕ)(P:0 < p)(K:p ≤ k)(r D:ℝ)
    (L:gridObjective k r ((p-1:ℕ):ℝ) D ≤ gridObjective k r p D)
    (R:gridObjective k r ((p:ℝ)+1) D ≤ gridObjective k r p D):
    countTri (k-p) ≤ r*countNorm k ∧ r*countNorm k ≤ countTri (k-p+1):=by
  have A:=grid_lower_increment k p K r D
  have M:p-1 ≤ k:=by omega
  have B:=grid_lower_increment k (p-1) M r D
  have C:((p-1:ℕ):ℝ)+1=(p:ℝ):=by norm_cast;omega
  rw [C,show k-(p-1)=k-p+1 by omega] at B
  exact ⟨by linarith only [R,A],by linarith only [L,B]⟩

theorem gap_neighbor_threshold (k q:ℕ)(Q:0 < q)(K:q ≤ k)(r U:ℝ)
    (L:gridObjective k r U (((q-1:ℕ):ℝ)/2) ≤ gridObjective k r U ((q:ℝ)/2))
    (R:gridObjective k r U (((q:ℝ)+1)/2) ≤ gridObjective k r U ((q:ℝ)/2)):
    gapStep k q r ≤ 0 ∧ 0 ≤ gapStep k (q-1) r:=by
  have A:=grid_gap_increment k q K r U
  have M:q-1 ≤ k:=by omega
  have B:=grid_gap_increment k (q-1) M r U
  have C:((q-1:ℕ):ℝ)+1=(q:ℝ):=by norm_cast;omega
  conv at B => lhs; rw [C]
  unfold gapStep
  exact ⟨by linarith only [R,A],by linarith only [L,B]⟩

/-- The gap-step decreases strictly on the critical window. The
condition is deliberately coarse: q ≥ 3k/4 and r∈[0,1]. -/
theorem gap_step_strict (k q:ℕ)(Q:q < k)(H:3*k ≤ 4*q)(r:ℝ)(R:0 ≤ r)(R1:r ≤ 1):
    gapStep k (q+1) r < gapStep k q r:=by
  let p:=q/2
  have P:p ≤ k:=by dsimp [p];omega
  have KP:k-q/2 ≤ q+1:=by omega
  have M:(q+1)/2=q/2 ∨ (q+1)/2=q/2+1:=by omega
  rcases M with M|M
  · unfold gapStep
    rw [M]
    push_cast
    nlinarith only [show 0 ≤ (q:ℝ) by positivity]
  · have A:k-(q/2+1)+1=k-q/2:=by omega
    have B:k-(q/2+1) ≤ k-q/2:=by omega
    have C:((k-(q/2+1):ℕ):ℝ)+1=((k-q/2:ℕ):ℝ):=by exact_mod_cast A
    have D:countTri (k-q/2)-countTri (k-(q/2+1))=(k-q/2:ℕ):=by
      unfold countTri
      nlinarith only [C]
    unfold gapStep
    rw [M]
    push_cast
    have E:((k-q/2:ℕ):ℝ) ≤ (q:ℝ)+1:=by exact_mod_cast KP
    have F:0 ≤ ((k-q/2:ℕ):ℝ):=by positivity
    have G:=mul_nonneg R F
    have I:=congrArg (fun z:ℝ=>(1-r)*z) D
    nlinarith only [E,G,I]

#print axioms lower_neighbor_threshold
#print axioms gap_neighbor_threshold
#print axioms gap_step_strict
end
end MathProofs.TwoSureAffineEnvelope
