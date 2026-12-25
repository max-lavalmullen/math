import MathProofs.CorrelationGapBlockThreeExactLocal
import MathProofs.CorrelationGapBlockThreeExactLattice
namespace MathProofs.CorrelationGapBlockThreeExactDual
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapBlockThreeSharp
open MathProofs.CorrelationGapBlockThreeLattice
open Filter Topology Finset
noncomputable section
set_option maxHeartbeats 1500000

private theorem add11 : (1:Fin 3)+1=2:=by decide
private theorem add12 : (1:Fin 3)+2=0:=by decide
private theorem add21 : (2:Fin 3)+1=0:=by decide
private theorem add22 : (2:Fin 3)+2=1:=by decide

theorem residual_cyclic (r:Fin 3)(t δ:ℝ)(x:Fin 3→ℝ)(j:Fin 3):
    residual r t δ (fun i=>x (i+j))=residual r t δ x:=by
  unfold residual
  rw [p3_cyclic]
  fin_cases j <;> simp [sum3,sq3,cross3,add11,add12,add21,add22] <;> ring

def scaledResidual (r:Fin 3)(t δ:ℝ)(x:Fin 3→ℝ):ℝ:=
  q3 x-k r t δ-s r t δ*sum3 x-
    t*(product3 x+g r t δ*sq3 x+h r t δ*cross3 x)

theorem residual_scale (r:Fin 3)(t δ:ℝ)(x:Fin 3→ℝ):
    residual r t δ (fun i=>t*x i)=t^2*scaledResidual r t δ x:=by
  unfold residual scaledResidual
  rw [p3_scale,sum3_scale,sq3_scale,cross3_scale]
  ring

theorem scaledResidual_tendsto (r:Fin 3)(δ:ℝ)(t:ℕ→ℝ)(T:Tendsto t atTop (𝓝 0))(x y z:ℤ):
    Tendsto (fun n=>scaledResidual r (t n) δ (latticePoint r x y z)) atTop (𝓝 (gap r x y z)):=by
  obtain ⟨K,S,G,H,D⟩:=dual_tendsto_zero r δ t T
  have P:Tendsto (fun n=>product3 (latticePoint r x y z)+g r (t n) δ*sq3 (latticePoint r x y z)+
      h r (t n) δ*cross3 (latticePoint r x y z)) atTop
      (𝓝 (product3 (latticePoint r x y z)+(-(7*residueSlope r.val)/24)*sq3 (latticePoint r x y z)+
        (-(29*residueSlope r.val)/24)*cross3 (latticePoint r x y z))) :=
    (tendsto_const_nhds.add (G.mul_const _)).add (H.mul_const _)
  have C:Tendsto (fun _:ℕ=>q3 (latticePoint r x y z)) atTop (𝓝 (q3 (latticePoint r x y z))):=tendsto_const_nhds
  have V:=((C.sub K).sub (S.mul_const (sum3 (latticePoint r x y z)))).sub (T.mul P)
  unfold scaledResidual gap
  convert V using 1 <;> simp

theorem each_grid_residual_eventual (r:Fin 3)(δ:ℝ)(t:ℕ→ℝ)(T:Tendsto t atTop (𝓝 0))(a b c:ℤ):
    ∀ᶠ n in atTop,0≤residual r (t n) δ (fun i=>t n*latticePoint r a b c i):=by
  have H:=lattice_gap_nonneg r a b c
  by_cases Z:gap r a b c=0
  · obtain ⟨j,L|L⟩:=lattice_gap_zero r a b c Z
    · filter_upwards with n
      simp_rw [L]
      have E:=residual_cyclic r (t n) δ (fun i=>t n*lowOffset r i) j
      rw [residual_low_zero] at E
      exact E.symm.le
    · filter_upwards with n
      simp_rw [L]
      have E:=residual_cyclic r (t n) δ (fun i=>t n*highOffset r i) j
      rw [residual_high_zero] at E
      exact E.symm.le
  · have P:0<gap r a b c:=lt_of_le_of_ne H (Ne.symm Z)
    have E:=scaledResidual_tendsto r δ t T a b c
    filter_upwards [E.eventually (eventually_gt_nhds P)] with n h
    rw [residual_scale]
    exact mul_nonneg (sq_nonneg _) h.le

theorem bounded_grid_eventual (r:Fin 3)(δ:ℝ)(t:ℕ→ℝ)(T:Tendsto t atTop (𝓝 0))(N:ℤ):
    ∀ᶠ n in atTop,∀a∈Icc (-N) N,∀b∈Icc (-N) N,∀c∈Icc (-N) N,
      0≤residual r (t n) δ (fun i=>t n*latticePoint r a b c i):=by
  apply (eventually_all_finset (Icc (-N) N)).2
  intro a ha
  apply (eventually_all_finset (Icc (-N) N)).2
  intro b hb
  apply (eventually_all_finset (Icc (-N) N)).2
  intro c hc
  exact each_grid_residual_eventual r δ t T a b c

theorem large_origin_residual (r:Fin 3)(t δ x y z:ℝ)(ht:0≤t)
    (hs:|s r t δ|≤1)(hg:|g r t δ|≤1)(hh:|h r t δ|≤1)(hk:|k r t δ|≤1)
    (hx:|x|≤1)(hy:|y|≤1)(hz:|z|≤1)(hzn:|z|≤1/100)
    (large:200*t≤max |x| (max |y| |z|)):
    0≤residual r t δ ![x,y,z]:=by
  let M:=max |x| (max |y| |z|)
  have MX:|x|≤M:=le_max_left _ _
  have MY:|y|≤M:=(le_max_left _ _).trans (le_max_right _ _)
  have MZ:|z|≤M:=(le_max_right _ _).trans (le_max_right _ _)
  have Mp:0≤M:=(abs_nonneg x).trans MX
  have S:M^2≤x^2+y^2+z^2:=by
    rcases le_total |x| (max |y| |z|) with h|h
    · rcases le_total |y| |z| with h2|h2
      · dsimp [M];rw [max_eq_right h,max_eq_right h2,sq_abs];nlinarith only [sq_nonneg x,sq_nonneg y]
      · dsimp [M];rw [max_eq_right h,max_eq_left h2,sq_abs];nlinarith only [sq_nonneg x,sq_nonneg z]
    · dsimp [M];rw [max_eq_left h,sq_abs];nlinarith only [sq_nonneg y,sq_nonneg z]
  have C:=origin_coercive x y z (abs_le.mp hzn).1 (abs_le.mp hzn).2
  have L:=dualPoly_lipschitz _ _ _ x y z 0 0 0 hs hg hh hx hy hz
    (by norm_num) (by norm_num) (by norm_num)
  have P:dualPoly (s r t δ) (g r t δ) (h r t δ) x y z≤15*M:=by
    simp [dualPoly] at L
    have H:=le_abs_self (dualPoly (s r t δ) (g r t δ) (h r t δ) x y z)
    unfold dualPoly at H ⊢
    linarith
  have K:=mul_le_mul_of_nonneg_left ((le_abs_self _).trans hk) (sq_nonneg t)
  have E:=mul_le_mul_of_nonneg_left P ht
  have A:=mul_nonneg (show 0≤M-200*t by exact sub_nonneg.mpr large) (show 0≤(1/10)*M+5*t by positivity)
  rw [residual_vec]
  nlinarith only [C,S,K,E,A,sq_nonneg t]

#print axioms each_grid_residual_eventual
#print axioms bounded_grid_eventual
#print axioms large_origin_residual
end
end MathProofs.CorrelationGapBlockThreeExactDual
