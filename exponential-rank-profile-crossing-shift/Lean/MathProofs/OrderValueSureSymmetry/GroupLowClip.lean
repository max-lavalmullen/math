import MathProofs.OrderValueSureSymmetry.GroupGapAverage
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {α:Type*}[DecidableEq α]

/-- On low ranks, clipping is negligible even without a tail estimate:
the only excess over the cap is bounded by the high-count fraction plus
the single endpoint correction. -/
theorem low_clip_point (q r t x:ℝ)(q0:0≤q)(rp:0<r)(tp:0<t)(x0:0≤x)
    (rt:r≤t):
    0≤(r+1)*q*(1/t)*x/(x+1)-min ((r+1)*q*(1/t)*x/(x+1)) (q-(1/t)*x/r) ∧
    (r+1)*q*(1/t)*x/(x+1)-min ((r+1)*q*(1/t)*x/(x+1)) (q-(1/t)*x/r)
      ≤max 0 (q*((r+1)/t-1))+x/(t*r):=by
  let V:ℝ:=(r+1)*q*(1/t)*x/(x+1)
  let C:ℝ:=q-(1/t)*x/r
  have P:0≤x/(t*r):=by positivity
  have I:x/(x+1)≤1:=(div_le_one (by positivity)).mpr (by linarith)
  have J:=mul_le_mul_of_nonneg_left I (show 0≤(r+1)*q*(1/t) by positivity)
  have E: (r+1)*q*(1/t)*(x/(x+1))=V:=by dsimp [V];ring
  have E2: (r+1)*q*(1/t)*1=q*(r+1)/t:=by ring
  rw [E,E2] at J
  change 0≤V-min V C ∧ V-min V C≤max 0 (q*((r+1)/t-1))+x/(t*r)
  refine ⟨sub_nonneg.mpr (min_le_left _ _),?_⟩
  have M:0≤max 0 (q*((r+1)/t-1)):=le_max_left _ _
  have M2:q*((r+1)/t-1)≤max 0 (q*((r+1)/t-1)):=le_max_right _ _
  by_cases H:V≤C
  · rw [min_eq_left H,sub_self];positivity
  · rw [min_eq_right (le_of_not_ge H)]
    have I:(1/t)*x/r=x/(t*r):=by ring
    dsimp [C];rw [I]
    linarith only [J,M2,show q*((r+1)/t-1)=q*(r+1)/t-q by ring]

theorem low_clip_avg (U:Finset α)(p:α→Prop)[DecidablePred p]
    (q:ℝ)(q0:0≤q)(r t:ℕ)(rp:0<r)(rt:r≤t)(hr:r≤U.card):
    subsetAvg U r (fun T=>((r:ℝ)+1)*q*(1/(t:ℝ))*(groupCount p T:ℝ)/((groupCount p T:ℝ)+1)-
      groupGap q (1/(t:ℝ)) r p T) ≤
      (if r=t then q/(t:ℝ) else 0)+(groupCount p U:ℝ)/((t:ℝ)*(U.card:ℝ)):=by
  have rpR:0<(r:ℝ):=by exact_mod_cast rp
  have tpR:0<(t:ℝ):=by exact_mod_cast (show 0<t by omega)
  have rtr:(r:ℝ)≤t:=by exact_mod_cast rt
  have K:max 0 (q*(((r:ℝ)+1)/(t:ℝ)-1))=(if r=t then q/(t:ℝ) else 0):=by
    by_cases H:r=t
    · subst t
      simp only [if_true]
      rw [show q*(((r:ℝ)+1)/(r:ℝ)-1)=q/(r:ℝ) by field_simp <;> ring,max_eq_right (by positivity)]
    · rw [if_neg H,max_eq_left]
      apply mul_nonpos_of_nonneg_of_nonpos q0
      apply sub_nonpos.mpr
      exact (div_le_one tpR).mpr (by exact_mod_cast (show r+1≤t by omega))
  have L:=subsetAvg_mono U r (fun T=>((r:ℝ)+1)*q*(1/(t:ℝ))*(groupCount p T:ℝ)/((groupCount p T:ℝ)+1)-groupGap q (1/(t:ℝ)) r p T) (fun T=>(if r=t then q/(t:ℝ) else 0)+(1/(t:ℝ))*((groupCount p T:ℝ)/(r:ℝ))) (by
    intro T h
    have H:=(low_clip_point q (r:ℝ) (t:ℝ) (groupCount p T:ℝ) q0 rpR tpR (by positivity) rtr).2
    rw [K] at H
    unfold groupGap
    convert H using 1 <;> ring)
  rw [subsetAvg_add,subsetAvg_const U r hr,subsetAvg_mul,group_count_mean U p r hr rp] at L
  exact L.trans_eq (by ring)

#print axioms low_clip_point
#print axioms low_clip_avg
end
end HeterogeneousSure
end OrderValue
