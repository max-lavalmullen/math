import MathProofs.OrderValueActiveSecondOrder.ThirdOrderRefinedLimit
namespace OrderValue
namespace HeterogeneousSure
noncomputable section
set_option maxHeartbeats 1500000

theorem mul_inv_pow_succ_real (w:ℝ)(wn:w≠0)(k:ℕ):w*w⁻¹^(k+1)=w⁻¹^k:=by
  rw [pow_succ]
  calc
    _=(w*w⁻¹)*w⁻¹^k:=by ring
    _=_:=by rw [mul_inv_cancel₀ wn,one_mul]

/-- The refined finite-panel deficit is controlled by a function whose
limit retains precisely the two optimized high-label penalties. -/
theorem refined_parameter_bound (b α w:ℝ)(bp:0<b)(b2:b^2=2/5)(ap:0<α)(w4:4≤w)
    (t4:4≤refinedT b w):
    let r:ℝ:=w^2
    let m:ℝ:=r^2
    let t:ℝ:=refinedT b w
    let A:ℝ:=refinedA α w
    let e:ℝ:=w⁻¹^8
    let H:ℝ:=Real.log (2*w^4)
    let N:ℝ:=(m+1)*(m+2)
    let S:ℝ:=(1-e)*(m-(t-1)/2-(m+1)/(A+1)-N*H/(2*t*(A+1)*(A+2)))-A/t
    w*(r*(2/5-m*S/(N*(5/2+1/(2*t))))-2*b/5)≤refinedCorrectionBound b α w:=by
  dsimp only
  have wp:0<w:=by linarith
  let r:ℝ:=w^2
  let t:ℝ:=refinedT b w
  let A:ℝ:=refinedA α w
  let e:ℝ:=w⁻¹^8
  let H:ℝ:=Real.log (2*w^4)
  let v:=refinedV b w
  let j:=refinedJ α w
  let j2:=refinedJ2 α w
  let a:=refinedQ α w
  let u:ℝ:=w⁻¹^2
  let er:ℝ:=w⁻¹^6
  have rp:0<r:=by positivity
  have tp:0<t:=by dsimp [t];exact_mod_cast (show 0<refinedT b w by omega)
  have A0:0≤A:=by positivity
  have vE:v=t/r:=rfl
  have vp:0<v:=by rw [vE];positivity
  have uE:u=1/r:=by simp [u,r,one_div,inv_pow]
  have floorU:t≤b*r:=by dsimp [t,refinedT,secondZ,r];exact Nat.floor_le (by positivity)
  have floorL:b*r<t+1:=by dsimp [t,refinedT,secondZ,r];exact Nat.lt_floor_add_one _
  have vb:v≤b:=by rw [vE];exact (div_le_iff₀ rp).mpr floorU
  have bu:b-v≤u:=by
    rw [vE,uE]
    apply (le_div_iff₀ rp).mpr
    have I:(b-t/r)*r=b*r-t:=by field_simp [rp.ne'] <;> ring
    rw [I];linarith only [floorL]
  have uv:u≤v:=by
    rw [uE,vE];apply div_le_div_of_nonneg_right _ rp.le
    dsimp [t];exact_mod_cast (show 1≤refinedT b w by omega)
  have e0:0≤e:=by positivity
  have e1:e≤1:=by
    dsimp [e]
    have I:w⁻¹≤1:=inv_le_one_of_one_le₀ (by linarith)
    exact pow_le_one₀ (by positivity) I
  have H0:0≤H:=by
    apply Real.log_nonneg
    have I:1≤w^4:=one_le_pow₀ (by linarith)
    linarith
  have jE:j/w=r/(A+1):=by dsimp [j,refinedJ,r,A];field_simp [wp.ne',show (refinedA α w:ℝ)+1≠0 by positivity];ring
  have j2E:j2/w=r/(A+2):=by dsimp [j2,refinedJ2,r,A];field_simp [wp.ne',show (refinedA α w:ℝ)+2≠0 by positivity];ring
  have aE:a/w=A/r^2:=by dsimp [a,refinedQ,r,A];field_simp [wp.ne'] <;> ring <;> simp
  have erE:er=e*r:=by
    dsimp [er,e,r]
    calc
      _=(w*w⁻¹)^2*w⁻¹^6:=by rw [mul_inv_cancel₀ wp.ne',one_pow,one_mul]
      _=_:=by ring
  have ID:=refined_witness_deficit_identity r t A e H rp tp A0
  have R1:w*(3*u+2*u^3)=3*w⁻¹+2*w⁻¹^5:=by
    dsimp [u]
    calc
      _=3*(w*w⁻¹^(1+1))+2*(w*w⁻¹^(5+1)):=by ring
      _=_:=by rw [mul_inv_pow_succ_real w wp.ne' 1,mul_inv_pow_succ_real w wp.ne' 5,pow_one]
  have R2:w*(3*u^2+2*u^4)=3*w⁻¹^3+2*w⁻¹^7:=by
    dsimp [u]
    calc
      _=3*(w*w⁻¹^(3+1))+2*(w*w⁻¹^(7+1)):=by ring
      _=_:=by rw [mul_inv_pow_succ_real w wp.ne' 3,mul_inv_pow_succ_real w wp.ne' 7]
  have R3:w*u^2=w⁻¹^3:=by dsimp [u];rw [←pow_mul];exact mul_inv_pow_succ_real w wp.ne' 3
  have R4:w*er=w⁻¹^5:=mul_inv_pow_succ_real w wp.ne' 5
  have R5:u^2=w⁻¹^4:=by dsimp [u];rw [←pow_mul]
  have R6:((1+u^2)*(1+2*u^2))=(1+w⁻¹^4)*(1+2*w⁻¹^4):=by rw [R5]
  -- Apply simplification to the right-hand side separately, keeping the
  -- exact normalized-deficit identity on the left.
  have RR:(2/5)*(w*(3*u+2*u^3)+(w*(3*u^2+2*u^4))/(5*v)+w*u^2/(2*v)+w*er+
        (1+u^2)*j+(1+u^2)*(1+2*u^2)*j*j2*(H/w)/(2*v)+a/v)=
      refinedCorrectionBound b α w:=by
    rw [R1,R2,R3,R4,R5]
    unfold refinedCorrectionBound
    change _=(2/5)*(3*w⁻¹+3*w⁻¹^5+(3*w⁻¹^3+2*w⁻¹^7)/(5*v)+w⁻¹^3/(2*v)+(1+w⁻¹^4)*j+(1+w⁻¹^4)*(1+2*w⁻¹^4)*j*j2*(H/w)/(2*v)+a/v)
    ring
  -- Re-express the normalized statement before substituting the identity.
  have B0:=refined_witness_coefficient w u v j j2 a e er H b wp (by positivity) vp uv
    (by dsimp [j,refinedJ];positivity) (by dsimp [j2,refinedJ2];positivity)
    (by dsimp [a,refinedQ];positivity) e0 e1 (by positivity) H0 bp b2 vb bu
  dsimp only at B0
  rw [RR] at B0
  dsimp only at ID
  rw [uE,vE,jE,j2E,aE,erE,←ID] at B0
  exact B0

#print axioms mul_inv_pow_succ_real
#print axioms refined_parameter_bound
end
end HeterogeneousSure
end OrderValue
