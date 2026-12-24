import MathProofs.OrderValueActiveSecondOrder.ThirdOrderWitnessRate
import MathProofs.OrderValueActiveSecondOrder.IntegerParameters
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem integer_witness_rate (b r:ℝ)(bp:0<b)(b2:b^2=2/5)(r4:4≤r):
    normalized_witness_deficit (1/r) ((secondZ b r:ℝ)/r)
      (r/((secondA r:ℝ)+1)) ((secondA r:ℝ)/r^2) (secondP r) (secondP r*r)≤2*b/5+10/Real.sqrt r:=by
  let s:=Real.sqrt r
  let u:=1/r
  let v:ℝ:=(secondZ b r:ℝ)/r
  let w:ℝ:=r/((secondA r:ℝ)+1)
  let A:ℝ:=(secondA r:ℝ)/r^2
  let q:=1/s
  have rp:0<r:=by linarith
  have sp:0<s:=Real.sqrt_pos.2 rp
  have s2:s^2=r:=Real.sq_sqrt rp.le
  have s1:1≤s:=by nlinarith only [r4,s2,sp]
  have sr:s≤r:=by rw [←s2];nlinarith only [mul_nonneg (sub_nonneg.mpr s1) sp.le]
  have b1:1/2≤b:=by nlinarith only [b2,bp]
  have u1:u≤1:=by dsimp [u];exact (div_le_iff₀ rp).mpr (by linarith)
  have un:0≤u:=by dsimp [u];positivity
  have uq:u≤q:=by dsimp [u,q];exact (div_le_div_iff₀ rp sp).mpr (by linarith)
  have qn:0≤q:=by dsimp [q];positivity
  have vb:v≤b:=by
    dsimp [v]
    exact (div_le_iff₀ rp).mpr (Nat.floor_le (mul_nonneg bp.le rp.le))
  have bu:b-v≤u:=by
    dsimp [v,u]
    have I:=Nat.lt_floor_add_one (b*r)
    have E:b-((secondZ b r:ℝ)/r)=(b*r-(secondZ b r:ℝ))/r:=by field_simp <;> ring
    rw [E]
    apply div_le_div_of_nonneg_right _ rp.le
    unfold secondZ
    linarith only [I]
  have vmin:1/4≤v:=by
    have U:u≤1/4:=by dsimp [u];apply (div_le_iff₀ rp).mpr;linarith
    linarith only [U,bu,b1]
  have wn:0≤w:=by dsimp [w];positivity
  have wq:w≤q:=by
    dsimp [w,q]
    have H:=Nat.lt_floor_add_one (r*Real.sqrt r)
    apply (div_le_div_iff₀ (by positivity) sp).mpr
    simpa [secondA,s] using H.le
  have An:0≤A:=by dsimp [A];positivity
  have Aq:A≤q:=by
    dsimp [A,q]
    apply (div_le_div_iff₀ (by positivity) sp).mpr
    have H:=mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg rp.le sp.le) : (secondA r:ℝ)≤r*s) sp.le
    have E:r*s*s=r^2:=by calc
      _=r*s^2:=by ring
      _=_:=by rw [s2];ring
    rw [E] at H
    simpa using H
  have en:0≤secondP r:=by unfold secondP;positivity
  have e1:secondP r≤1:=by
    have E:secondP r=u^4:=by unfold secondP u;ring
    rw [E]
    exact pow_le_one₀ un u1
  have erq:secondP r*r≤q:=by
    have E:secondP r*r=u^3:=by unfold secondP u;field_simp <;> ring
    rw [E]
    have D:u^3≤u:=by
      have H:u^2≤1:=pow_le_one₀ un u1
      nlinarith only [mul_nonneg un (sub_nonneg.mpr H)]
    exact D.trans uq
  have I:=normalized_witness_rate u v w A (secondP r) (secondP r*r) b q un u1 uq qn vmin vb bu bp b2 wn wq An Aq en e1 erq
  change normalized_witness_deficit u v w A (secondP r) (secondP r*r)≤2*b/5+10/s
  convert I using 1
  ring

#print axioms integer_witness_rate
end
end HeterogeneousSure
end OrderValue
