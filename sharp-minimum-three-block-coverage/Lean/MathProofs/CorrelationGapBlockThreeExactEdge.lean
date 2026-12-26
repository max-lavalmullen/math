import MathProofs.CorrelationGapBlockThreeExactContinuity
namespace MathProofs.CorrelationGapBlockThreeExactDual
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapBlockThreeLattice
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

def edgeQuadratic (r:Fin 3)(t δ:ℝ):ℝ:=49/324-t*g r t δ
def edgeLinear (r:Fin 3)(t δ:ℝ):ℝ:=(49/162)*δ-s r t δ-2*g r t δ*(a t δ-1/3)+(2/3)*h r t δ

theorem edge_difference (r:Fin 3)(t δ m:ℝ):
    residual r t δ ![a t δ+t*m-1/3,-1/3,-1/3]-
      residual r t δ ![a t δ-1/3,-1/3,-1/3]=
      t^2*(edgeQuadratic r t δ*m^2+edgeLinear r t δ*m):=by
  unfold residual edgeQuadratic edgeLinear
  rw [p3_rare,p3_rare]
  simp [sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  unfold a
  ring

theorem integer_sq_ge_abs (m:ℤ):|(m:ℝ)|≤(m:ℝ)^2:=by
  by_cases H:0≤(m:ℝ)
  · rw [abs_of_nonneg H]
    nlinarith only [integer_adjacent m]
  · rw [abs_of_neg (lt_of_not_ge H)]
    nlinarith only [integer_negative_adjacent m]

theorem edge_nonneg (D E:ℝ)(hD:0≤D)(hE:|E|≤D)(m:ℤ):0≤D*(m:ℝ)^2+E*(m:ℝ):=by
  have H:=mul_le_mul_of_nonneg_left (integer_sq_ge_abs m) hD
  have K:=mul_le_mul_of_nonneg_right hE (abs_nonneg (m:ℝ))
  have J:=neg_abs_le (E*(m:ℝ))
  rw [abs_mul] at J
  linarith only [H,K,J]

theorem edge_coefficients_tendsto (r:Fin 3)(δ:ℝ)(t:ℕ→ℝ)(T:Tendsto t atTop (𝓝 0)):
    Tendsto (fun n=>edgeQuadratic r (t n) δ) atTop (𝓝 (49/324)) ∧
      Tendsto (fun n=>edgeLinear r (t n) δ) atTop (𝓝 ((49/162)*δ-(3/2)*residueSlope r.val)):=by
  obtain ⟨K,S,G,H,D⟩:=dual_tendsto_zero r δ t T
  have C:Tendsto (fun n=>a (t n) δ-1/3) atTop (𝓝 (11/21)):=by
    unfold a
    have V: Tendsto (fun n=>6/7+δ*t n-1/3) atTop (𝓝 (6/7+δ*0-1/3)) :=
      (tendsto_const_nhds.add (T.const_mul δ)).sub_const (1/3:ℝ)
    convert V using 1 <;> norm_num
  constructor
  · unfold edgeQuadratic
    simpa using (tendsto_const_nhds.sub (T.mul G) :
      Tendsto (fun n=>49/324-t n*g r (t n) δ) atTop (𝓝 (49/324-0*(-(7*residueSlope r.val)/24))))
  · unfold edgeLinear
    have J:Tendsto (fun n=>(49/162)*δ-s r (t n) δ-2*g r (t n) δ*(a (t n) δ-1/3)+(2/3)*h r (t n) δ)
      atTop (𝓝 ((49/162)*δ-residueSlope r.val-2*(-(7*residueSlope r.val)/24)*(11/21)+(2/3)*(-(29*residueSlope r.val)/24))) :=
      ((tendsto_const_nhds.sub S).sub ((G.const_mul 2).mul C)).add (H.const_mul (2/3))
    convert J using 1 <;> ring

theorem edge_grid_eventual (r:Fin 3)(δ:ℝ)(t:ℕ→ℝ)(T:Tendsto t atTop (𝓝 0))
    (near:|(49/162)*δ-(3/2)*residueSlope r.val|<49/324):
    ∀ᶠ n in atTop,∀m:ℤ,0≤residual r (t n) δ ![a (t n) δ+t n*(m:ℝ)-1/3,-1/3,-1/3]:=by
  obtain ⟨D,E⟩:=edge_coefficients_tendsto r δ t T
  let c:ℝ:=((49/162)*δ-(3/2)*residueSlope r.val)
  have EA:Tendsto (fun n=>|edgeLinear r (t n) δ|) atTop (𝓝 |c|):=E.abs
  have Gap:Tendsto (fun n=>edgeQuadratic r (t n) δ-|edgeLinear r (t n) δ|)
      atTop (𝓝 (49/324-|c|)):=D.sub EA
  filter_upwards [determinant_eventual r δ t T,
      Gap.eventually (eventually_gt_nhds (show 0<49/324-|c| by linarith only [near]))] with n detp gap
  intro m
  have Dp:0≤edgeQuadratic r (t n) δ:=by linarith only [gap,abs_nonneg (edgeLinear r (t n) δ)]
  have Ep:|edgeLinear r (t n) δ|≤edgeQuadratic r (t n) δ:=by linarith
  have J:=edge_nonneg _ _ Dp Ep m
  have Z:=edge_difference r (t n) δ (m:ℝ)
  rw [active_contact_zero r (t n) δ detp,sub_zero] at Z
  rw [Z]
  exact mul_nonneg (sq_nonneg _) J

#print axioms edge_grid_eventual
end
end MathProofs.CorrelationGapBlockThreeExactDual
