import MathProofs.OrderValueStrongAverage.StabilityProfile
import MathProofs.OrderValueStrongAverage.StabilityInterpret
import MathProofs.OrderValueStrongAverage.Strict42
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 0

def xStar42 (i:Fin 42):ℝ:=if i.val<11 then 548262/1537897 else 558272/1537897
def yStar42 (i:Fin 42):ℝ:=if i.val<11 then 79794/1537897 else 69784/1537897
def cStar42 (i:Fin 42):ℝ:=if i.val<11 then 638066/1537897 else 628056/1537897

theorem star_xy (i:Fin 42):xStar42 i+yStar42 i=628056/1537897:=by
  unfold xStar42 yStar42
  split <;> norm_num

theorem star_bc (i:Fin 42):(1186328/1537897:ℝ)-xStar42 i=cStar42 i:=by
  unfold xStar42 cStar42
  split <;> norm_num

theorem star_c_lower (i:Fin 42):(628056/1537897:ℝ)≤cStar42 i:=by
  unfold cStar42
  split <;> norm_num

theorem profile_x (i:Fin 42):(profile42 (xIndex i):ℝ)=xStar42 i:=by
  have ne0:xIndex i≠0:=by intro h; have T:=congrArg Fin.val h; simp [xIndex] at T <;> omega
  have ne1:xIndex i≠1:=by intro h; have T:=congrArg Fin.val h; simp [xIndex] at T <;> omega
  have ne2:xIndex i≠2:=by intro h; have T:=congrArg Fin.val h; simp [xIndex] at T <;> omega
  unfold profile42
  rw [if_neg ne0,if_neg ne1,if_neg ne2]
  simp only [xIndex,show 3+i.val<14 ↔ i.val<11 by omega,show 3+i.val<45 by omega,if_true]
  unfold xStar42
  split <;> push_cast <;> norm_num

theorem profile_y (i:Fin 42):(profile42 (yIndex i):ℝ)=yStar42 i:=by
  have ne0:yIndex i≠0:=by intro h; have T:=congrArg Fin.val h; simp [yIndex] at T <;> omega
  have ne1:yIndex i≠1:=by intro h; have T:=congrArg Fin.val h; simp [yIndex] at T <;> omega
  have ne2:yIndex i≠2:=by intro h; have T:=congrArg Fin.val h; simp [yIndex] at T <;> omega
  unfold profile42
  rw [if_neg ne0,if_neg ne1,if_neg ne2]
  simp only [yIndex,show ¬45+i.val<14 by omega,show ¬45+i.val<45 by omega,
    show 45+i.val<56 ↔ i.val<11 by omega,show 45+i.val<87 by omega,if_false,if_true]
  unfold yStar42
  split <;> push_cast <;> norm_num

/-- All 42 active labels participate in the same quantitative rigidity
estimate, with error measured in stopping-value units. -/
theorem active42_sorted_stability {F:ℝ→ℝ}{c:Fin 42→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 42)),(c i:ℝ)≤B)
    (act:∀ i:Fin 42,B≤F (c i))(sorted:Antitone c):
    let R:=M.RB univ
    let η:=M.HB univ-(45406349082953/45745262998392:ℝ)*R
    0≤η ∧
    |B-(1186328/1537897:ℝ)*R|≤217086*η ∧
    |F B-(1814384/1537897:ℝ)*R|≤217086*η ∧
    |F 0-(628056/1537897:ℝ)*R|≤217086*η ∧
    (∀ i:Fin 42, |deficit F B (c i)-xStar42 i*R|≤217086*η ∧
      |surplus F B (c i)-yStar42 i*R|≤217086*η ∧
      |(c i:ℝ)-cStar42 i*R|≤651258*η ∧
      0≤F 0+(c i:ℝ)-F (c i) ∧ F 0+(c i:ℝ)-F (c i)≤651258*η):=by
  dsimp only
  let R:=M.RB univ
  let η:=M.HB univ-(45406349082953/45745262998392:ℝ)*R
  let v:=value B (F B) (F 0) (fun i=>deficit F B (c i)) (fun i=>surplus F B (c i))
      (fun i=>subsetAvg univ (i.val+1) (subsetG M))
  have vals:=target_value_actual M hF muB bounds act sorted
  have vr:dot rCoeff42 v=R:=vals.1
  have gap:∑ j:Fin 87,(reducedWeight j:ℝ)*dot (realRow ⟨j.val,by omega⟩) v= -η:=by
    rw [weightedRowSum]
    change dot (target (338913915439/45745262998392:ℚ)) v/1892= -η
    rw [show dot (target (338913915439/45745262998392:ℚ)) v/1892 = _ from vals.2]
    dsimp [η,R];ring
  have hrow:=actual_row_nonpos M hF muB bounds act sorted
  have T(k:Fin 88):=profile42_stable v hrow R η vr gap k
  have ge:0≤η:=by
    have H:=strong_active_42_sorted M hF muB bounds act sorted
    dsimp [η,R]
    linarith only [H]
  have hb:=T 0
  rw [lift_eq_unit 0 (by decide),dot_unit] at hb
  change |B-(profile42 0:ℝ)*R|≤217086*η at hb
  norm_num [profile42] at hb
  have hC:=T 1
  rw [lift_eq_unit 1 (by decide),dot_unit] at hC
  change |F B-(profile42 1:ℝ)*R|≤217086*η at hC
  norm_num [profile42] at hC
  have hμ:=T 2
  rw [lift_eq_unit 2 (by decide),dot_unit] at hμ
  change |F 0-(profile42 2:ℝ)*R|≤217086*η at hμ
  rw [show profile42 2=(628056/1537897:ℚ) by decide +kernel] at hμ
  push_cast at hμ
  refine ⟨ge,hb,hC,hμ,?_⟩
  intro i
  have hx:=T (xIndex i)
  have nx:xIndex i≠87:=by intro h;have t:=congrArg Fin.val h;simp [xIndex] at t;omega
  rw [lift_eq_unit _ nx,dot_unit,reducedCoord_x,profile_x] at hx
  change |deficit F B (c i)-xStar42 i*R|≤217086*η at hx
  have hy:=T (yIndex i)
  have ny:yIndex i≠87:=by intro h;have t:=congrArg Fin.val h;simp [yIndex] at t;omega
  rw [lift_eq_unit _ ny,dot_unit,reducedCoord_y,profile_y] at hy
  change |surplus F B (c i)-yStar42 i*R|≤217086*η at hy
  obtain ⟨hc,hn,hint⟩:=squeeze_actual_strike hF (NNReal.coe_nonneg (c i)) (mul_nonneg (by norm_num) ge) (star_xy i) hb hμ hx hy
  rw [star_bc] at hc
  rw [show 3*(217086*η)=651258*η by ring] at hc hint
  exact ⟨hx,hy,hc,hn,hint⟩

/-- Expected truncated payoff controls an actual tail probability without
requiring any moment above the first. -/
theorem tail_from_truncation {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)
    (c t:ℝ)(c0:0≤c)(t0:0≤t):
    min c t * P.real {w| t≤X w}≤∫ w,min (X w) c ∂P:=by
  let Y:=fun w=>min (X w) c
  have iy:Integrable Y P:=ix.inf (integrable_const c)
  have py:0≤ᵐ[P] Y:=px.mono fun w h=>le_min h c0
  have H:=mul_meas_ge_le_integral_of_nonneg py iy (min c t)
  have sub:{w|t≤X w}⊆{w|min c t≤Y w}:=by
    intro w hw
    exact le_min (le_trans (min_le_right c t) hw) (min_le_left c t)
  exact (mul_le_mul_of_nonneg_left (measureReal_mono sub) (le_min c0 t0)).trans H

#print axioms active42_sorted_stability
#print axioms tail_from_truncation
end
end StrongAverage
end HeterogeneousSure
end OrderValue
