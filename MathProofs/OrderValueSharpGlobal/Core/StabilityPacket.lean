import MathProofs.OrderValueSharpGlobal.Core.SharpAnalyticPacket
namespace SharpIntervals
open OrderValue

def lamBox : B := ⟨256,256⟩

theorem lam_inside : Inside lamBox ((1:ℝ)/2^40) := by
  norm_num [Inside,InBounds,lamBox,val,Q]

def shiftedSlopeCost (x : B) (f : Sl) : B := mul x (add f.d lamBox)

theorem shifted_cost_upper {x : B} {f : Sl} {h u v : ℝ} (hx : Inside x h)
    (hf : Satisfies f h u v) : v-u+(1:ℝ)/2^40*h ≤ val (shiftedSlopeCost x f).hi := by
  obtain ⟨_,_,d,hd,hs⟩ := hf
  change v-u=h*d at hs
  rw [hs, mul_comm ((1:ℝ)/2^40) h, ←mul_add]
  exact (mul_sound hx (add_sound hd lam_inside)).2

def shiftedStepCosts (a b k p w y z d : B) : B :=
  let (f1,f2,f3,f4,f5) := steps a b k p w y z d
  add (add (add (add (shiftedSlopeCost p f1) (shiftedSlopeCost w f2)) (shiftedSlopeCost y f3)) (shiftedSlopeCost z f4)) (shiftedSlopeCost d f5)

set_option maxHeartbeats 5000000 in
theorem shifted_telescoped_upper {A Bp K P W Y Z D : B} {a b k p w y z d : ℝ}
    (ha : Inside A a) (hb : Inside Bp b) (hk : Inside K k)
    (hp : Inside P p) (hw : Inside W w) (hy : Inside Y y) (hz : Inside Z z) (hd : Inside D d)
    (Hok : stepGuards A Bp K P W Y Z D = true) :
    blendExact a b k p w y z d-blendExact a b k 0 0 0 0 0 +
      (1:ℝ)/2^40*(p+w+y+z+d) ≤
      val (shiftedStepCosts A Bp K P W Y Z D).hi := by
  simp only [stepGuards, Bool.and_eq_true, blendGood_spec, and_assoc] at Hok
  rcases Hok with ⟨h₁,h₂,h₃,h₄,h₅⟩
  have C {Box : B} {v h : ℝ} (hv : Inside Box v) := ofConst_sound (h:=h) hv
  have O {h : ℝ} := C (h:=h) inside_zero
  have g₁ := shifted_cost_upper hp (blendEval_sound (C ha) (C hb) (C hk) (ofStep_sound hp) O O O O h₁)
  have g₂ := shifted_cost_upper hw (blendEval_sound (C ha) (C hb) (C hk) (C hp) (ofStep_sound hw) O O O h₂)
  have g₃ := shifted_cost_upper hy (blendEval_sound (C ha) (C hb) (C hk) (C hp) (C hw) (ofStep_sound hy) O O h₃)
  have g₄ := shifted_cost_upper hz (blendEval_sound (C ha) (C hb) (C hk) (C hp) (C hw) (C hy) (ofStep_sound hz) O h₄)
  have g₅ := shifted_cost_upper hd (blendEval_sound (C ha) (C hb) (C hk) (C hp) (C hw) (C hy) (C hz) (ofStep_sound hd) h₅)
  simp only [shiftedStepCosts,steps,add,val_add]
  linarith only [g₁,g₂,g₃,g₄,g₅,
    show ((1:ℝ)/2^40)*(p+w+y+z+d) =
      ((1:ℝ)/2^40)*p+((1:ℝ)/2^40)*w+((1:ℝ)/2^40)*y+((1:ℝ)/2^40)*z+((1:ℝ)/2^40)*d by ring]

#print axioms shifted_telescoped_upper
def squareReserveGood (a terms : B) : Bool :=
  decide ((2^25)*Q*terms.hi ≤ (14*2^22-8)*(dist a)^2)

theorem candidate_margin_plus_reserve
    {a d : ℝ} {D costs : B} (ha0 : 0 ≤ a) (ha1 : a < 2)
    (hD : Inside D (a-(8-(200-16*Real.sqrt 102)/217)/(16-9*((200-16*Real.sqrt 102)/217))))
    (hc : d ≤ val costs.hi) (ok : squareReserveGood D costs = true) :
    let k := (200-16*Real.sqrt 102)/217
    (9*a^2*k - 16*a^2 - 2*a*k + 16*a - 24*k)/(4*(2-a)) + d + ((1:ℝ)/2^22)*(a-(8-k)/(16-9*k))^2 ≤ 0 := by
  let k := (200-16*Real.sqrt 102)/217
  let x := a-(8-k)/(16-9*k)
  have H : val (dist D) ≤ |x| := abs_ge_dist hD
  have q := qpos
  have bound : (val (dist D))^2 ≤ x^2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (val_nonneg (dist_nonneg D)) H 2
  have O := of_decide_eq_true ok
  have O' : (2^25 : ℝ)*(Q : ℝ)*(costs.hi : ℝ) ≤ (14*2^22-8)*((dist D : ℤ) : ℝ)^2 := by
    exact_mod_cast O
  have v : val costs.hi ≤ ((14/8:ℝ)-1/2^22)*(val (dist D))^2 := by
    have eL : val costs.hi = ((2^25:ℝ)*(Q : ℝ)*(costs.hi : ℝ))/((2^25:ℝ)*(Q : ℝ)^2) := by
      unfold val
      field_simp [q.ne']
      <;> ring
    have eR : ((14/8:ℝ)-1/2^22)*(val (dist D))^2 =
        (14*2^22-8)*((dist D : ℤ) : ℝ)^2/((2^25:ℝ)*(Q : ℝ)^2) := by
      unfold val
      have hcoef : ((14/8:ℝ)-1/2^22) = (14*2^22-8)/2^25 := by norm_num
      rw [hcoef, div_pow]
      ring
    rw [eL,eR]
    exact div_le_div_of_nonneg_right O' (by positivity)
  have bnd := candidate_baseline_margin ha0 ha1
  dsimp only at bnd ⊢
  have b' := mul_le_mul_of_nonneg_left bound (by norm_num : (0 : ℝ) ≤ 14/8-1/2^22)
  linarith only [bnd,b',hc,v]

#print axioms candidate_margin_plus_reserve
def stabilityPacket (A Bp P W Y Z D : B) : Bool :=
  stepGuards A Bp exactKBox P W Y Z D &&
  squareReserveGood (sub A optBox) (shiftedStepCosts A Bp exactKBox P W Y Z D)

theorem stabilityPacket_sound {A Bp P W Y Z D : B} {a b p w y z d : ℝ}
    (ha : Inside A a) (hb : Inside Bp b)
    (hp : Inside P p) (hw : Inside W w) (hy : Inside Y y)
    (hz : Inside Z z) (hd : Inside D d)
    (a0 : 0 < a) (iab : a < b) (b1 : b < 1) (t3 : 0 < a+y-(b*p+w))
    (ok : stabilityPacket A Bp P W Y Z D = true) :
    replayExpr a b exactK p w y z d + ((1:ℝ)/2^40)*(p+w+y+z+d) +
      ((1:ℝ)/2^22)*(a-(8-exactK)/(16-9*exactK))^2 ≤ 0 := by
  simp only [stabilityPacket,Bool.and_eq_true] at ok
  have H := shifted_telescoped_upper ha hb exactK_inside hp hw hy hz hd ok.1
  have I := candidate_margin_plus_reserve a0.le (by linarith)
    (sub_sound ha opt_inside) H ok.2
  have k0 : 0 ≤ exactK :=
    (by norm_num : (0 : ℝ) ≤ 1769950275/10000000000).trans candidate_k_interval.1
  have hT : ((a+y)+-((b*p)+w)) * (2 : ℝ)⁻¹ ≠ 0 := by
    apply ne_of_gt
    rw [← sub_eq_add_neg]
    exact mul_pos t3 (by norm_num)
  have f := simplified_eq_replay (k:=exactK) (z:=z) (d:=d) a0.ne' (by linarith) (by linarith) hT
  rw [blendExact_eq_simplified, f] at I
  have r₀ : blendExact a b exactK 0 0 0 0 0 = replayExpr a b exactK 0 0 0 0 0 := by
    rw [blendExact_eq_simplified]
    apply simplified_eq_replay a0.ne' (by linarith) (by linarith)
    norm_num
    linarith
  rw [r₀,replayExpr_zero_alt a0 iab b1 k0] at I
  dsimp only [exactK] at I ⊢
  linarith only [I]

#print axioms stabilityPacket_sound
end SharpIntervals
