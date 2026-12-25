import MathProofs.CorrelationGapBlockThreePerturbLocal
import MathProofs.CorrelationGapBlockThreeCompact
namespace MathProofs.CorrelationGapBlockThreeLattice
open MathProofs.CorrelationGapBlockThreeSharp Set
noncomputable section
set_option maxHeartbeats 1500000

theorem cube_abs (x:ℝ)(h0:-(1/3:ℝ)≤x)(h1:x≤2/3):|x|≤1:=by
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem rare_active_perturb (t s k x y z:ℝ)(ht:0≤t)(hs:|s|≤1)(hk:k≤1)
    (hx0:-(1/3:ℝ)≤x)(hx1:x≤2/3)(hy0:-(1/3:ℝ)≤y)(hy1:y≤2/3)
    (hz0:-(1/3:ℝ)≤z)(hz1:z≤2/3)
    (nx:|x-11/21|≤1/100)(ny:|y-(-(1/3))|≤1/100)(nz:|z-(-(1/3))|≤1/100):
    t*R s x y z+t^2*k-P x y z≤10000000*t^2*sqNorm x y z:=by
  have C:=active_coercive (x-11/21) (y-(-(1/3))) (z-(-(1/3)))
      (abs_le.mp nx).1 (abs_le.mp nx).2 (by linarith) (abs_le.mp ny).2
      (by linarith) (abs_le.mp nz).2
  have A:(1/20)*sqNorm (x-11/21) (y-(-(1/3))) (z-(-(1/3)))≤P x y z:=by
    unfold sqNorm
    convert C using 1 <;> ring
  have Away:1/100≤sqNorm x y z:=by
    have X:= (abs_le.mp nx).1
    have H:=mul_nonneg (show 0≤x-1/10 by linarith) (show 0≤x+1/10 by linarith)
    unfold sqNorm
    nlinarith only [H,sq_nonneg y,sq_nonneg z]
  exact local_rare_bound t s k x y z (11/21) (-(1/3)) (-(1/3)) ht hs hk
    (cube_abs x hx0 hx1) (cube_abs y hy0 hy1) (cube_abs z hz0 hz1)
    (by apply abs_le.mpr;constructor <;> norm_num) (by apply abs_le.mpr;constructor <;> norm_num) (by apply abs_le.mpr;constructor <;> norm_num) (by convert (R_contacts s).2.1 using 1 <;> ring) A Away

theorem rare_full_perturb (t s k x y z:ℝ)(ht:0≤t)(hs:|s|≤1)(hk:k≤1)
    (hx0:-(1/3:ℝ)≤x)(hx1:x≤2/3)(hy0:-(1/3:ℝ)≤y)(hy1:y≤2/3)
    (hz0:-(1/3:ℝ)≤z)(hz1:z≤2/3)
    (nx:|x-2/3|≤1/100)(ny:|y-2/3|≤1/100)(nz:|z-2/3|≤1/100):
    t*R s x y z+t^2*k-P x y z≤10000000*t^2*sqNorm x y z:=by
  have C:=full_coercive (2/3-x) (2/3-y) (2/3-z)
      (by linarith) (by linarith only [(abs_le.mp nx).1])
      (by linarith) (by linarith only [(abs_le.mp ny).1])
      (by linarith) (by linarith only [(abs_le.mp nz).1])
  have A:(1/20)*sqNorm (x-2/3) (y-2/3) (z-2/3)≤P x y z:=by
    unfold sqNorm
    convert C using 1 <;> ring
  have Away:1/100≤sqNorm x y z:=by
    have X:= (abs_le.mp nx).1
    have H:=mul_nonneg (show 0≤x-1/10 by linarith) (show 0≤x+1/10 by linarith)
    unfold sqNorm
    nlinarith only [H,sq_nonneg y,sq_nonneg z]
  exact local_rare_bound t s k x y z (2/3) (2/3) (2/3) ht hs hk
    (cube_abs x hx0 hx1) (cube_abs y hy0 hy1) (cube_abs z hz0 hz1)
    (by apply abs_le.mpr;constructor <;> norm_num) (by apply abs_le.mpr;constructor <;> norm_num) (by apply abs_le.mpr;constructor <;> norm_num) (R_contacts s).2.2 A Away

/-- Uniform perturbed quadratic certificate, conditional only on the exact
lattice envelope at the point, which is proved for each residue separately. -/
theorem perturbed_dual_global (s k:ℝ)(hs:|s|≤1)(hk:k≤1):
    ∃t0:ℝ,0<t0 ∧ ∀t:ℝ,0<t→t≤t0→∀x y z:ℝ,
      -(1/3:ℝ)≤x→x≤2/3→ -(1/3:ℝ)≤y→y≤2/3→ -(1/3:ℝ)≤z→z≤2/3→
      k*t^2+t*s*(x+y+z)≤Q x y z→
      t*R s x y z+t^2*k-P x y z≤10000000*t^3+10000000*t^2*sqNorm x y z:=by
  obtain ⟨δ,D,away⟩:=away_positive
  let t0:=min 1 (δ/13)
  refine ⟨t0,lt_min (by norm_num) (by positivity),?_⟩
  intro t ht ht0 x y z hx0 hx1 hy0 hy1 hz0 hz1 G
  have X:=cube_abs x hx0 hx1
  have Y:=cube_abs y hy0 hy1
  have Z:=cube_abs z hz0 hz1
  have V:0≤sqNorm x y z:=by unfold sqNorm;positivity
  have E:0≤10000000*t^2*sqNorm x y z:=by positivity
  have T:0≤10000000*t^3:=by positivity
  let p:Point:=(x,y,z)
  have hc:p∈cube:=⟨⟨hx0,hx1⟩,⟨⟨hy0,hy1⟩,⟨hz0,hz1⟩⟩⟩
  by_cases H:p∈nearSet
  · simp only [p,nearSet,mem_union,or_assoc,Metric.mem_ball,Prod.dist_eq,Prod.fst,Prod.snd,
      Real.dist_eq,max_lt_iff] at H
    rcases H with H|H|H|H|H
    · have K:=local_origin_bound t s k x y z ht hs hk X Y Z (by simpa using H.2.2.le) G
      linarith only [K,E]
    · have K:=rare_full_perturb t s k x y z ht.le hs hk hx0 hx1 hy0 hy1 hz0 hz1 H.1.le H.2.1.le H.2.2.le
      linarith only [K,T]
    · have K:=rare_active_perturb t s k x y z ht.le hs hk hx0 hx1 hy0 hy1 hz0 hz1 H.1.le H.2.1.le H.2.2.le
      linarith only [K,T]
    · have K:=rare_active_perturb t s k y x z ht.le hs hk hy0 hy1 hx0 hx1 hz0 hz1 H.2.1.le H.1.le H.2.2.le
      unfold R P sqNorm at K ⊢
      nlinarith only [K,T]
    · have K:=rare_active_perturb t s k z x y ht.le hs hk hz0 hz1 hx0 hx1 hy0 hy1 H.2.2.le H.1.le H.2.1.le
      unfold R P sqNorm at K ⊢
      nlinarith only [K,T]
  · have Pa:δ≤P x y z:=away p ⟨hc,H⟩
    have Rb:=R_origin_bound s x y z hs X Y Z
    unfold absNorm at Rb
    have B:R s x y z≤12:=by linarith
    have B1:=mul_le_mul_of_nonneg_left B ht.le
    have B2:=mul_le_mul_of_nonneg_left hk (sq_nonneg t)
    have t1:t≤1:=ht0.trans (min_le_left _ _)
    have td:t≤δ/13:=ht0.trans (min_le_right _ _)
    have W:=mul_nonneg ht.le (show 0≤1-t by linarith)
    nlinarith only [Pa,B1,B2,W,td,E,T]

#print axioms perturbed_dual_global
end
end MathProofs.CorrelationGapBlockThreeLattice
