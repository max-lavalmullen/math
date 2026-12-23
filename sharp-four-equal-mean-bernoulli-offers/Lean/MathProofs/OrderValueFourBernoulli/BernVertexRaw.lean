import MathProofs.OrderValueFourBernoulli.BernVertexRawBase
namespace OrderValue
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
/-- Integer comparison with positive denominators, avoiding reduction of rationals. -/
def bernRawMargin (v : Fin 4→ℤ) (m : Nat) : Bool :=
 let H := bernHExpr.evalRaw v (fun k=>some (bernPolicy m k))
 let R := bernRExpr.evalRaw v (fun _=>none)
 decide (1067362599210*R.num*H.den ≤ 1099511627776*H.num*R.den)

theorem bernRawCompare_sound (H R : BernRaw) (H0 : 0<H.den) (R0 : 0<R.den)
    (ok : 1067362599210*R.num*H.den ≤ 1099511627776*H.num*R.den) :
    ((1067362599210:ℚ)/1099511627776)*R.val≤H.val := by
  have Hq : 0<(H.den:ℚ) := by exact_mod_cast H0
  have Rq : 0<(R.den:ℚ) := by exact_mod_cast R0
  have K : (1067362599210:ℚ)*(R.num:ℚ)*(H.den:ℚ)≤1099511627776*(H.num:ℚ)*(R.den:ℚ) := by exact_mod_cast ok
  have D : (0:ℚ)<1099511627776*(R.den:ℚ) := mul_pos (by norm_num) Rq
  have J : (1067362599210:ℚ)*(R.num:ℚ)/(1099511627776*(R.den:ℚ))≤(H.num:ℚ)/(H.den:ℚ) :=
    (div_le_div_iff₀ D Hq).2 (by nlinarith only [K])
  unfold BernRaw.val
  convert J using 1 <;> ring

theorem bernRawMargin_sound (v : Fin 4→ℤ) (m : Nat) (ok : bernRawMargin v m=true) :
 ((1067362599210:ℚ)/1099511627776)*bernRExpr.evalQ (fun i=>(v i:ℚ)/(bernScale:ℚ)) (fun _=>none)≤
 bernHExpr.evalQ (fun i=>(v i:ℚ)/(bernScale:ℚ)) (fun k=>some (bernPolicy m k)) := by
  rw [← BernExpr.evalRaw_val,← BernExpr.evalRaw_val]
  apply bernRawCompare_sound _ _ (BernExpr.evalRaw_pos _ _ _) (BernExpr.evalRaw_pos _ _ _)
  simpa only [bernRawMargin,decide_eq_true_eq] using ok

#print axioms BernExpr.evalRaw_val
#print axioms bernRawMargin_sound
end OrderValue
