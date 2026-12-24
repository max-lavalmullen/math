import MathProofs.OrderValueActiveSecondOrder.ThirdOrderTradeoff
import MathProofs.OrderValueActiveSecondOrder.IntegerParameters
namespace OrderValue
namespace HeterogeneousSure
noncomputable section
set_option maxHeartbeats 1000000

/-- With an allegedly too-small third-order gap, the second-order slack
budget is strictly smaller than the new overslope tradeoff allows. -/
theorem third_order_small_budget (m z w b δ:ℝ)(wlarge:50000≤w)(w2:w^2=z)(z2:z^2=m)
    (bp:0<b)(b2:b^2=2/5)(δsmall:δ≤2*b/5+1/(1000*w)):
    δ≤1 ∧ 1<z/5 ∧ δ*((5/2)*((m+1)*(m+2))/m^2+90/z)-b≤1/(200*w):=by
  have wp:0<w:=by linarith
  have zp:0<z:=by rw [←w2];positivity
  have mp:0<m:=by rw [←z2];positivity
  have b1:b≤3/4:=by nlinarith only [b2,bp,mul_self_nonneg (b-3/4)]
  have w1:1≤w:=by linarith
  have z1:1≤z:=by rw [←w2];nlinarith only [w1,mul_nonneg (sub_nonneg.mpr w1) wp.le]
  have m1:1≤m:=by rw [←z2];nlinarith only [z1,mul_nonneg (sub_nonneg.mpr z1) zp.le]
  have z5:1<z/5:=by rw [←w2];nlinarith only [wlarge,mul_nonneg (sub_nonneg.mpr wlarge) (show 0≤w+50000 by positivity)]
  have δ1:δ≤1:=by
    have H:1/(1000*w)≤1/1000:=by apply (div_le_div_iff₀ (by positivity) (by norm_num: (0:ℝ)<1000)).mpr;linarith
    linarith only [δsmall,b1,H]
  let N:ℝ:=(m+1)*(m+2)
  have Ndiff:N/m^2-1≤5/m:=by
    have I:N/m^2-1=3/m+2/m^2:=by dsimp [N];field_simp <;> ring
    have H:2/m^2≤2/m:=by
      apply (div_le_div_iff₀ (by positivity) mp).mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr m1) mp.le]
    rw [I]
    calc
      _≤3/m+2/m:=add_le_add_left H _
      _=_:=by ring
  have Nz:N/m^2-1≥0:=by
    apply sub_nonneg.mpr
    apply (le_div_iff₀ (by positivity)).mpr
    dsimp [N];nlinarith only [m1]
  have M:1/m≤1/z:=by
    apply (div_le_div_iff₀ mp zp).mpr
    rw [←z2];nlinarith only [z1,mul_nonneg (sub_nonneg.mpr z1) zp.le]
  have Qp:0≤(5/2)*(N/m^2-1)+90/z:=by linarith only [Nz,show 0≤90/z by positivity]
  have Qhi:(5/2)*(N/m^2-1)+90/z≤103/z:=by
    have H:0≤1/z:=by positivity
    calc
      _≤(5/2)*(5/m)+90/z:=by linarith only [Ndiff]
      _=(25/2)*(1/m)+90*(1/z):=by ring
      _≤(25/2+90)*(1/z):=by linarith only [M]
      _≤103*(1/z):=by linarith only [H]
      _=_:=by ring
  have Z:103/z≤1/(400*w):=by
    apply (div_le_div_iff₀ zp (by positivity)).mpr
    rw [←w2];nlinarith only [mul_nonneg (sub_nonneg.mpr wlarge) wp.le,wp]
  have eq:δ*((5/2)*N/m^2+90/z)-b=(5/2)*(δ-2*b/5)+δ*((5/2)*(N/m^2-1)+90/z):=by ring
  refine ⟨δ1,z5,?_⟩
  change δ*((5/2)*N/m^2+90/z)-b≤1/(200*w)
  rw [eq]
  have H:=mul_le_mul_of_nonneg_right δ1 Qp
  have J:(5/2)*(δ-2*b/5)≤1/(400*w):=by
    have E:(5/2)*(1/(1000*w))=1/(400*w):=by ring
    rw [←E];linarith only [δsmall]
  have E:1/(400*w)+1/(400*w)=1/(200*w):=by ring
  linarith only [H,Qhi,Z,J,E]

/-- The quantitative rank localization ensures k=floor(sqrt(z)) is
below the crossing and the crossing is at most z, in the small-budget case. -/
theorem third_order_choose_rank (m t z w b S:ℝ)(wlarge:50000≤w)(w2:w^2=z)(z2:z^2=m)
    (bp:0<b)(b2:b^2=2/5)(vlo:1/90≤t/z)(sq:(t/z-b)^2≤72*S)(small:S≤1/(200*w)):
    let k:ℕ:=⌊w⌋₊
    1≤k ∧ (k:ℝ)≤t ∧ t≤z ∧ t≤m/2 ∧ w/2≤(k:ℝ) ∧ (k:ℝ)≤w:=by
  dsimp only
  let k:=⌊w⌋₊
  have wp:0<w:=by linarith
  have zp:0<z:=by rw [←w2];positivity
  have b1:b≤3/4:=by nlinarith only [b2,bp,mul_self_nonneg (b-3/4)]
  have tlo:z/90≤t:=by
    have H:=mul_le_mul_of_nonneg_right vlo zp.le
    have E:t/z*z=t:=by field_simp
    rw [E] at H
    convert H using 1
    ring
  have thi:t≤z:=by
    by_contra! h
    have U:1<t/z:=(lt_div_iff₀ zp).mpr (by linarith)
    have I:(1/4:ℝ)^2≤(t/z-b)^2:=by nlinarith only [U,b1,mul_nonneg (show 0≤t/z-b-1/4 by linarith) (show 0≤t/z-b+1/4 by linarith)]
    have J:72/(200*w)<(1/4:ℝ)^2:=by apply (div_lt_iff₀ (by positivity)).mpr;linarith
    have E:72*(1/(200*w))=72/(200*w):=by ring
    nlinarith only [I,J,E,sq,small]
  have W:w≤z/90:=by rw [←w2];nlinarith only [mul_nonneg (show 0≤w-90 by linarith) wp.le]
  have Z:z≤m/2:=by rw [←z2,←w2];nlinarith only [mul_nonneg (show 0≤w^2-2 by nlinarith only [wlarge,mul_nonneg (sub_nonneg.mpr wlarge) wp.le]) (sq_nonneg w)]
  have kU:(k:ℝ)≤w:=Nat.floor_le wp.le
  have kL:w/2≤(k:ℝ):=by have H:=Nat.lt_floor_add_one w;change w<(k:ℝ)+1 at H;linarith only [H,wlarge]
  exact ⟨by exact_mod_cast (show (1:ℝ)≤(k:ℝ) by linarith only [kL,wlarge]),kU.trans (W.trans tlo),thi,thi.trans Z,kL,kU⟩

#print axioms third_order_small_budget
#print axioms third_order_choose_rank
end
end HeterogeneousSure
end OrderValue
