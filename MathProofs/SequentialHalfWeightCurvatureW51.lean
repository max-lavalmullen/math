import MathProofs.SequentialCurvatureCheapRowsW51

open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
noncomputable section
set_option maxHeartbeats 4000000

/-- In the paper's entire weight box, w ≤ 1/2 forces the exponential mixing
    coefficient K ≥ 2. This halves the uniform real state-weight bound. -/
theorem fixedStateWeight_half_upper_w51 {b w u z : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hw : w ∈ Ioo 0 1) (hhalf : w ≤ 1/2) :
    fixedStateWeight b w u z ≤ b*u^3 := by
  let P := Real.exp (b*u*z)
  let N := Real.exp (-(b*u*z))
  let K := 2*((1-w)/w)*Real.exp (b^2*u^2/2)
  let D := P+N+K
  have hp : 0 < P := Real.exp_pos _
  have hn : 0 < N := Real.exp_pos _
  have hPN : P*N=1 := by
    dsimp [P,N]; rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hratio : 1 ≤ (1-w)/w := (le_div_iff₀ hw.1).2 (by linarith only [hhalf])
  have hE : 1 ≤ Real.exp (b^2*u^2/2) := by
    rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr (by positivity)
  have hK : 2 ≤ K := by
    dsimp [K]
    have h := mul_le_mul hratio hE (by norm_num) (by linarith only [hratio] : 0 ≤ (1-w)/w)
    linarith only [h]
  have hD : 0 < D := by dsimp [D]; linarith only [hp,hn,hK]
  have hA : 2*N+K ≤ 2*D := by dsimp [D]; linarith only [hp,hn,hK]
  have hK2 : 4 ≤ K^2 := by
    simpa only [show (2:ℝ)^2=4 by norm_num] using pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)) hK 2
  have hS2 : 4 ≤ (P+N)^2 := by nlinarith only [sq_nonneg (P-N), hPN]
  have hB : 4+K*(P+N) ≤ D^2/2 := by
    dsimp only [D]; nlinarith only [hK2,hS2]
  have hN : (2*N+K)*(4+K*(P+N)) ≤ D^3 := by
    have hK0 : 0 ≤ K := by linarith only [hK]
    have H := mul_le_mul hA hB
      (show 0 ≤ 4+K*(P+N) by positivity) (show 0 ≤ 2*D by positivity)
    exact H.trans_eq (by ring)
  rw [←fixedStateWeight_exp b w u z hw]
  change b*u^3*(2*N+K)*(4+K*(P+N))/D^3 ≤ b*u^3
  apply (div_le_iff₀ (pow_pos hD 3)).2
  calc
    _ = (b*u^3)*((2*N+K)*(4+K*(P+N))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hN (by positivity)

theorem shiftedFixedFirst_half_time_weight_w51 {a b w u z : ℝ}
    (hb : 0 ≤ b) (hu : 0 ≤ u) (hz : 0 ≤ z) (hw : w ∈ Ioo 0 1) (hhalf : w ≤ 1/2) :
    -(b*u^4*(z*phi z)) ≤ shiftedFixedStateFirstW39 a b w u z := by
  have hP := (fixedStateWeight_bounds b w u (z+a*u) hb hu hw).1
  have hM := fixedStateWeight_half_upper_w51 (z:= -z+a*u) hb hu hw hhalf
  have hD : -(b*u^3) ≤ fixedStateWeight b w u (z+a*u)-fixedStateWeight b w u (-z+a*u) := by
    linarith only [hP,hM]
  have hG : 0 ≤ u*z*phi z := mul_nonneg (mul_nonneg hu hz) (phi_pos z).le
  unfold shiftedFixedStateFirstW39
  calc
    _ = (u*z*phi z)*(-(b*u^3)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD hG

/-- A certified lower bound for a whole observation row without evaluating
    either logistic weight at any of the observation nodes for that time. -/
theorem curvature_half_inner_lower_w51 {d a b w u S : ℝ} {n : ℕ}
    (hd : 0 ≤ d) (hb : 0 ≤ b) (hu : 0 ≤ u) (hw : w ∈ Ioo 0 1) (hhalf : w ≤ 1/2)
    (hMass : curvatureObsMassW51 d n ≤ S) :
    -(b*u^4*S) ≤ curvatureInnerW51 d n a b w u := by
  let C := b*u^4
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have h1 : -(C*S) ≤ -(C*curvatureObsMassW51 d n) :=
    neg_le_neg (mul_le_mul_of_nonneg_left hMass hC)
  apply h1.trans
  unfold curvatureObsMassW51 curvatureInnerW51
  rw [← neg_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q _
  let z := compositeNode 0 d n q
  let t := compositeWeight 0 d n q
  have hpoint := shiftedFixedFirst_half_time_weight_w51 (a:=a) hb hu
    (positive_compositeNode_w51 hd q) hw hhalf
  have hq := mul_le_mul_of_nonneg_left hpoint (nonnegative_compositeWeight_w51 hd q)
  change -C*(t*(z*phi z)) ≤ t*shiftedFixedStateFirstW39 a b w u z
  calc
    _ = t*(-(C*(z*phi z))) := by ring
    _ ≤ _ := hq

def curvatureHalfTimeBoxW51 (n : ℕ) (p : QNode n) : DyadicBox :=
  let U := ratBox (quadNodeQ 0 1 n p)
  let V := ratBox (quadWeightQ 0 1 n p)
  ((ratio 553 625).mul (V.mul (U.squareBox.squareBox))).neg

/-- The cheap row's lower endpoint can replace the expensive scalar row without
    changing the quadrature, strength slab, or integration error argument. -/
theorem curvature_half_time_lower_w51 {d a b w : ℝ} {nx ny : ℕ}
    (hd : 0 ≤ d) (hb : b ∈ Icc (0:ℝ) (2212/1000)) (hw : w ∈ Ioo 0 1) (hhalf : w ≤ 1/2)
    (hMass : curvatureObsMassW51 d ny ≤ 2/5) (p : QNode nx) :
    (curvatureHalfTimeBoxW51 nx p).lower ≤ compositeWeight 0 1 nx p *
      curvatureInnerW51 d ny a b w (compositeNode 0 1 nx p) := by
  let u := compositeNode 0 1 nx p
  let t := compositeWeight 0 1 nx p
  have hu : 0 ≤ u := positive_compositeNode_w51 (by norm_num) p
  have ht : 0 ≤ t := nonnegative_compositeWeight_w51 (by norm_num) p
  have hU : (ratBox (quadNodeQ 0 1 nx p)).Holds u := by
    simpa [u,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 1 nx p)
  have hT : (ratBox (quadWeightQ 0 1 nx p)).Holds t := by
    simpa [t,quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 1 nx p)
  have hH := (holds_neg (holds_mul (holds_ratio 553 625 (by decide)) (holds_mul hT
    (holds_squareBox (holds_squareBox hU))))).1
  have hL := curvature_half_inner_lower_w51 (a:=a) (b:=b) (w:=w) (u:=u) hd hb.1 hu hw hhalf hMass
  have hcoef : b*(2/5) ≤ (553:ℝ)/625 := by linarith only [hb.2]
  have hprod := mul_le_mul_of_nonneg_right hcoef (mul_nonneg ht (pow_nonneg hu 4))
  have hwL := mul_le_mul_of_nonneg_left hL ht
  change (curvatureHalfTimeBoxW51 nx p).lower ≤ t*curvatureInnerW51 d ny a b w u
  calc
    _ ≤ -((553:ℝ)/625*(t*((u^2)^2))) := hH
    _ = -((553:ℝ)/625*(t*u^4)) := by ring
    _ ≤ -(b*(2/5)*(t*u^4)) := neg_le_neg hprod
    _ = t*(-(b*u^4*(2/5))) := by ring
    _ ≤ _ := hwL

#print axioms curvature_half_time_lower_w51
#print axioms fixedStateWeight_half_upper_w51
#print axioms shiftedFixedFirst_half_time_weight_w51
end
end MathProofs.SequentialRobustLearning
