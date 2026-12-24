import MathProofs.OrderValueActiveSecondOrder.ThirdOrderClippedParamBound
namespace OrderValue
namespace HeterogeneousSure
noncomputable section
set_option maxHeartbeats 1500000

theorem clipped_correction_rate (b α w:ℝ)(bh:1/2≤b)(b1:b≤1)(ah:1/2≤α)(a1:α≤1)
    (w4:4≤w):
    clippedCorrectionBound b α w 20000≤(2/5)*(1/α+α/b)+1000000/w:=by
  let u:=w⁻¹
  let v:=refinedV b w
  let j:=refinedJ α w
  let j2:=refinedJ2 α w
  let A:=refinedQ α w
  let D:ℝ:=(1+u^4)*(1+2*u^4)
  have wp:0<w:=by linarith
  have bp:0<b:=by linarith
  have ap:0<α:=by linarith
  have u0:0<u:=by dsimp [u];positivity
  have u1:u≤1:=inv_le_one_of_one_le₀ (by linarith)
  have u4:u≤1/4:=by dsimp [u];rw [←one_div];apply (div_le_iff₀ wp).mpr;linarith
  have Tlow:b*w^2<(refinedT b w:ℝ)+1:=by unfold refinedT secondZ;exact Nat.lt_floor_add_one _
  have Tup:(refinedT b w:ℝ)≤b*w^2:=by unfold refinedT secondZ;exact Nat.floor_le (by positivity)
  have Vupper:v≤b:=(div_le_iff₀ (sq_pos_of_pos wp)).mpr Tup
  have Vdiff:b-v≤u^2:=by
    dsimp [v,refinedV,u];rw [inv_pow]
    have I:0<w^2:=by positivity
    rw [←one_div]
    have E:b-(refinedT b w:ℝ)/w^2=(b*w^2-(refinedT b w:ℝ))/w^2:=by field_simp [I.ne'] <;> ring
    rw [E]
    exact div_le_div_of_nonneg_right (by linarith only [Tlow]) I.le
  have vh:1/4≤v:=by
    have I:u^2≤1/16:=by nlinarith only [mul_nonneg (sub_nonneg.mpr u4) (show 0≤u+1/4 by positivity)]
    linarith only [Vdiff,bh,I]
  have vp:0<v:=by linarith
  have Alo:α*w^3<(refinedA α w:ℝ)+1:=by unfold refinedA secondZ;exact Nat.lt_floor_add_one _
  have Aup:(refinedA α w:ℝ)≤α*w^3:=by unfold refinedA secondZ;exact Nat.floor_le (by positivity)
  have J1:j≤1/α:=by
    apply (div_le_div_iff₀ (by positivity) ap).mpr
    linarith only [Alo]
  have J2:j2≤1/α:=by
    apply (div_le_div_iff₀ (by positivity) ap).mpr
    linarith only [Alo]
  have Jpos:0≤j:=by dsimp [j,refinedJ];positivity
  have J2pos:0≤j2:=by dsimp [j2,refinedJ2];positivity
  have Jtwo:1/α≤2:=by apply (div_le_iff₀ ap).mpr;linarith
  have Aupper:A≤α:=(div_le_iff₀ (pow_pos wp 3)).mpr Aup
  have Up (n:ℕ)(hn:1≤n):u^n≤u:=by
    obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hn
    rw [pow_add,pow_one]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ u0.le u1) u0.le).trans_eq (mul_one _)
  have Dbound:D≤2:=by
    have L:u^4≤1/4:=(Up 4 (by norm_num)).trans u4
    dsimp [D]
    have H:=mul_le_mul (show 1+u^4≤5/4 by linarith) (show 1+2*u^4≤3/2 by linarith) (by positivity) (by norm_num : (0:ℝ)≤5/4)
    linarith
  have T1:3*u+3*u^5≤6*u:=by linarith only [Up 5 (by norm_num)]
  have T2:(3*u^3+2*u^7)/(5*v)≤4*u:=by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [Up 3 (by norm_num),Up 7 (by norm_num),mul_nonneg u0.le (sub_nonneg.mpr vh)]
  have T3:u^3/(2*v)≤2*u:=by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [Up 3 (by norm_num),mul_nonneg u0.le (sub_nonneg.mpr vh)]
  have T4:(1+u^4)*j≤1/α+2*u:=by
    have I:=mul_le_mul (Up 4 (by norm_num)) (J1.trans Jtwo) Jpos u0.le
    nlinarith only [J1,I]
  have T5:D*j*j2*(20000/w)/(2*v)≤320000*u:=by
    have Dpos:0≤D:=by dsimp [D];positivity
    have I:D*j≤2*2:=mul_le_mul Dbound (J1.trans Jtwo) Jpos (by norm_num)
    have I2:D*j*j2≤8:=by nlinarith only [mul_le_mul I (J2.trans Jtwo) J2pos (by norm_num)]
    have E:20000/w=20000*u:=by dsimp [u];ring
    rw [E]
    apply (div_le_iff₀ (by positivity)).mpr
    have I3:=mul_le_mul_of_nonneg_right I2 (show 0≤20000*u by positivity)
    nlinarith only [I3,mul_nonneg u0.le (sub_nonneg.mpr vh)]
  have T6:A/v≤α/b+8*u:=by
    have I:A/v≤α/v:=div_le_div_of_nonneg_right Aupper vp.le
    have E:α/v-α/b=α*(b-v)/(v*b):=by field_simp [vp.ne',bp.ne'];ring
    have J:α*(b-v)≤u^2:=mul_le_mul a1 Vdiff (sub_nonneg.mpr Vupper) (by norm_num) |>.trans_eq (one_mul _)
    have K:1/8≤v*b:=by nlinarith only [mul_le_mul vh bh (by norm_num) vp.le]
    have O:α*(b-v)/(v*b)≤8*u^2:=by
      apply (div_le_iff₀ (mul_pos vp bp)).mpr
      nlinarith only [J,mul_nonneg (sq_nonneg u) (sub_nonneg.mpr K)]
    rw [←E] at O
    linarith only [I,O,Up 2 (by norm_num)]
  change (2/5)*(3*u+3*u^5+(3*u^3+2*u^7)/(5*v)+u^3/(2*v)+(1+u^4)*j+D*j*j2*(20000/w)/(2*v)+A/v)≤_
  change _≤(2/5)*(1/α+α/b)+1000000*u
  linarith only [T1,T2,T3,T4,T5,T6,u0]

#print axioms clipped_correction_rate
end
end HeterogeneousSure
end OrderValue
