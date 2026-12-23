import MathProofs.SequentialCurvatureCheapRowsW51

open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
noncomputable section
set_option maxHeartbeats 4000000

/-- The scalar exponential factor has sharp upper bound 16/27 over
    positive reciprocal P and N and mixing constant K ≥ 2. -/
theorem sharp_exponential_factor_w54 {P N K : ℝ} (hp : 0 < P) (hn : 0 < N)
    (hPN : P*N = 1) (hK : 2 ≤ K) :
    ((2*N+K)*(4+K*(P+N)))/(P+N+K)^3 ≤ (16/27:ℝ) := by
  let S := P+N
  let D := S+K
  change _ / D^3 ≤ _
  have hD : 0 < D := by dsimp [D,S]; linarith only [hp,hn,hK]
  apply (div_le_iff₀ (pow_pos hD 3)).2
  have hN : (2*N+K)*(4+K*(P+N)) ≤ (16/27:ℝ)*D^3 := by
    change (2*N+K)*(4+K*S) ≤ (16/27:ℝ)*D^3
    let k := K-2
    have hk : 0 ≤ k := sub_nonneg.mpr hK
    have hSmul : S*N = N^2+1 := by dsimp [S]; nlinarith only [hPN]
    have hDmul : D*N = N^2+1+K*N := by dsimp [D,S]; nlinarith only [hPN]
    have hBmul : (4+K*S)*N = 4*N+K*(N^2+1) := by
      calc
        _ = 4*N+K*(S*N) := by ring
        _ = _ := by rw [hSmul]
    let p0 := 4*(N-2)^2*(N+1)^3*(4*N+1)
    let p1 := -6*N^5+84*N^4+126*N^3+84*N^2+48*N
    let p2 := 3*N^2*(7*N^2+32*N+7)
    have hCert : 16*(D*N)^3 - 27*(2*N+K)*((4+K*S)*N)*N^2 =
        p0+k*p1+k^2*p2+16*k^3*N^3 := by
      rw [hDmul,hBmul]
      dsimp only [p0,p1,p2,k]
      ring
    have hPos : 0 ≤ p0+k*p1+k^2*p2+16*k^3*N^3 := by
      have h0 : 0 ≤ p0 := by dsimp [p0]; positivity
      have h2 : 0 ≤ p2 := by dsimp [p2]; positivity
      have h3 : 0 ≤ 16*k^3*N^3 := by positivity
      by_cases h : N ≤ 4
      · have h1 : 0 ≤ p1 := by
          dsimp only [p1]
          have h5 : N^5 ≤ 4*N^4 := by
            nlinarith only [mul_le_mul_of_nonneg_left h (pow_nonneg hn.le 4)]
          nlinarith only [h5, pow_nonneg hn.le 4, pow_nonneg hn.le 3, pow_nonneg hn.le 2, hn.le]
        exact add_nonneg (add_nonneg (add_nonneg h0 (mul_nonneg hk h1))
          (mul_nonneg (sq_nonneg k) h2)) h3
      · have h4 : 4 ≤ N := le_of_not_ge h
        have hc : N/2 ≤ N-2 := by linarith only [h4]
        have h0' : 4*N^6 ≤ p0 := by
          have ha : (N/2)^2 ≤ (N-2)^2 := pow_le_pow_left₀ (by positivity) hc 2
          have hb : N^3 ≤ (N+1)^3 := pow_le_pow_left₀ hn.le (by linarith) 3
          have H := mul_le_mul (mul_le_mul ha hb (pow_nonneg hn.le 3)
              (sq_nonneg (N-2))) (show 4*N ≤ 4*N+1 by linarith)
              (show 0 ≤ 4*N by positivity) (show 0 ≤ (N-2)^2*(N+1)^3 by positivity)
          unfold p0
          linarith only [mul_le_mul_of_nonneg_left H (show (0:ℝ) ≤ 4 by norm_num)]
        have h1' : -6*N^5 ≤ p1 := by
          dsimp only [p1]
          nlinarith only [pow_nonneg hn.le 4, pow_nonneg hn.le 3, pow_nonneg hn.le 2, hn.le]
        have h2' : 21*N^4 ≤ p2 := by
          dsimp only [p2]
          nlinarith only [pow_nonneg hn.le 3, pow_nonneg hn.le 2]
        have hRest : 0 ≤ 4*N^2 - 6*k*N + 21*k^2 := by
          nlinarith only [sq_nonneg (N-k),sq_nonneg N,sq_nonneg k]
        calc
          0 ≤ N^4*(4*N^2 - 6*k*N + 21*k^2) := mul_nonneg (pow_nonneg hn.le 4) hRest
          _ = 4*N^6 + k*(-6*N^5) + k^2*(21*N^4) := by ring
          _ ≤ p0+k*p1+k^2*p2 := add_le_add (add_le_add h0' (mul_le_mul_of_nonneg_left h1' hk))
              (mul_le_mul_of_nonneg_left h2' (sq_nonneg k))
          _ ≤ _ := le_add_of_nonneg_right h3
    have hPos' : 0 ≤ 16*(D*N)^3 - 27*(2*N+K)*((4+K*S)*N)*N^2 := by rw [hCert]; exact hPos
    have hMul : 0 ≤ (16*D^3 - 27*((2*N+K)*(4+K*S)))*N^3 := by
      convert hPos' using 1 <;> ring
    have hRef : 0 ≤ 16*D^3 - 27*((2*N+K)*(4+K*S)) :=
      nonneg_of_mul_nonneg_left hMul (pow_pos hn 3)
    linarith only [hRef]
  exact hN

theorem sharp_exponential_factor_equality_w54 :
    ((2*(2:ℝ)+2)*(4+2*((1/2:ℝ)+2)))/(((1/2:ℝ)+2+2)^3) = (16/27:ℝ) := by
  norm_num

/-- In the paper's entire weight box, w ≤ 1/2 forces the exponential mixing
    coefficient K ≥ 2. Jointly bounding the numerator factors gives a
    sharp 16/27 uniform bound without evaluating exponentials. -/
theorem fixedStateWeight_sharp_upper_w54 {b w u z : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hw : w ∈ Ioo 0 1) (hhalf : w ≤ 1/2) :
    fixedStateWeight b w u z ≤ (16/27:ℝ)*b*u^3 := by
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
  have hN : (2*N+K)*(4+K*(P+N)) ≤ (16/27:ℝ)*D^3 :=
    (div_le_iff₀ (pow_pos hD 3)).1 (sharp_exponential_factor_w54 hp hn hPN hK)
  rw [←fixedStateWeight_exp b w u z hw]
  change b*u^3*(2*N+K)*(4+K*(P+N))/D^3 ≤ (16/27:ℝ)*b*u^3
  apply (div_le_iff₀ (pow_pos hD 3)).2
  calc
    _ = (b*u^3)*((2*N+K)*(4+K*(P+N))) := by ring
    _ ≤ (b*u^3)*((16/27:ℝ)*D^3) := mul_le_mul_of_nonneg_left hN (by positivity)
    _ = _ := by ring

theorem shiftedFixedFirst_sharp_time_weight_w54 {a b w u z : ℝ}
    (hb : 0 ≤ b) (hu : 0 ≤ u) (hz : 0 ≤ z) (hw : w ∈ Ioo 0 1) (hhalf : w ≤ 1/2) :
    -((16/27:ℝ)*b*u^4*(z*phi z)) ≤ shiftedFixedStateFirstW39 a b w u z := by
  have hP := (fixedStateWeight_bounds b w u (z+a*u) hb hu hw).1
  have hM := fixedStateWeight_sharp_upper_w54 (z:= -z+a*u) hb hu hw hhalf
  have hD : -((16/27:ℝ)*b*u^3) ≤ fixedStateWeight b w u (z+a*u)-fixedStateWeight b w u (-z+a*u) := by
    linarith only [hP,hM]
  have hG : 0 ≤ u*z*phi z := mul_nonneg (mul_nonneg hu hz) (phi_pos z).le
  unfold shiftedFixedStateFirstW39
  calc
    _ = (u*z*phi z)*(-((16/27:ℝ)*b*u^3)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD hG

/-- A certified lower bound for a whole observation row without evaluating
    either logistic weight at any of the observation nodes for that time. -/
theorem curvature_sharp_inner_lower_w54 {d a b w u S : ℝ} {n : ℕ}
    (hd : 0 ≤ d) (hb : 0 ≤ b) (hu : 0 ≤ u) (hw : w ∈ Ioo 0 1) (hhalf : w ≤ 1/2)
    (hMass : curvatureObsMassW51 d n ≤ S) :
    -((16/27:ℝ)*b*u^4*S) ≤ curvatureInnerW51 d n a b w u := by
  let C := (16/27:ℝ)*b*u^4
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
  have hpoint := shiftedFixedFirst_sharp_time_weight_w54 (a:=a) hb hu
    (positive_compositeNode_w51 hd q) hw hhalf
  have hq := mul_le_mul_of_nonneg_left hpoint (nonnegative_compositeWeight_w51 hd q)
  change -C*(t*(z*phi z)) ≤ t*shiftedFixedStateFirstW39 a b w u z
  calc
    _ = t*(-(C*(z*phi z))) := by ring
    _ ≤ _ := hq

def curvatureSharpTimeBoxW54 (n : ℕ) (p : QNode n) : DyadicBox :=
  let U := ratBox (quadNodeQ 0 1 n p)
  let V := ratBox (quadWeightQ 0 1 n p)
  ((ratio 8848 16875).mul (V.mul (U.squareBox.squareBox))).neg

/-- The cheap row's lower endpoint can replace the expensive scalar row without
    changing the quadrature, strength slab, or integration error argument. -/
theorem curvature_sharp_time_lower_w54 {d a b w : ℝ} {nx ny : ℕ}
    (hd : 0 ≤ d) (hb : b ∈ Icc (0:ℝ) (2212/1000)) (hw : w ∈ Ioo 0 1) (hhalf : w ≤ 1/2)
    (hMass : curvatureObsMassW51 d ny ≤ 2/5) (p : QNode nx) :
    (curvatureSharpTimeBoxW54 nx p).lower ≤ compositeWeight 0 1 nx p *
      curvatureInnerW51 d ny a b w (compositeNode 0 1 nx p) := by
  let u := compositeNode 0 1 nx p
  let t := compositeWeight 0 1 nx p
  have hu : 0 ≤ u := positive_compositeNode_w51 (by norm_num) p
  have ht : 0 ≤ t := nonnegative_compositeWeight_w51 (by norm_num) p
  have hU : (ratBox (quadNodeQ 0 1 nx p)).Holds u := by
    simpa [u,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 1 nx p)
  have hT : (ratBox (quadWeightQ 0 1 nx p)).Holds t := by
    simpa [t,quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 1 nx p)
  have hH := (holds_neg (holds_mul (holds_ratio 8848 16875 (by decide)) (holds_mul hT
    (holds_squareBox (holds_squareBox hU))))).1
  have hL := curvature_sharp_inner_lower_w54 (a:=a) (b:=b) (w:=w) (u:=u) hd hb.1 hu hw hhalf hMass
  have hcoef : (16/27:ℝ)*b*(2/5) ≤ (8848:ℝ)/16875 := by linarith only [hb.2]
  have hprod := mul_le_mul_of_nonneg_right hcoef (mul_nonneg ht (pow_nonneg hu 4))
  have hwL := mul_le_mul_of_nonneg_left hL ht
  change (curvatureSharpTimeBoxW54 nx p).lower ≤ t*curvatureInnerW51 d ny a b w u
  calc
    _ ≤ -((8848:ℝ)/16875*(t*((u^2)^2))) := hH
    _ = -((8848:ℝ)/16875*(t*u^4)) := by ring
    _ ≤ -((16/27:ℝ)*b*(2/5)*(t*u^4)) := neg_le_neg hprod
    _ = t*(-((16/27:ℝ)*b*u^4*(2/5))) := by ring
    _ ≤ _ := hwL

#print axioms sharp_exponential_factor_w54
#print axioms sharp_exponential_factor_equality_w54
#print axioms curvature_sharp_time_lower_w54
#print axioms fixedStateWeight_sharp_upper_w54
#print axioms shiftedFixedFirst_sharp_time_weight_w54
end
end MathProofs.SequentialRobustLearning
